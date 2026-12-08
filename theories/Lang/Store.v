(** * States and answers

    A state is a finite map from names to values, [store]; the values are
    those of lecture 9.  A state is admissible for Δ when every variable
    of Δ is present with a value of its declared type (plan, stage 0).
    Reading or writing an absent variable is stuck ([SAbsent]) and
    creates nothing: in lecture 10 this cannot be observed, but a write
    that created a variable would not be local, which the frame rule of
    lecture 11 needs.

    An answer of the evaluator carries the final state with the value.
    The reasons of being stuck are the bounds of an array ([SBounds]),
    the shortening of an empty array ([SEmpty]), an absent state variable
    ([SAbsent]) and a mistake of types ([SType]); a typed program from an
    admissible state is stuck only by the first two (stage 1). *)

From Stdlib Require Import String List Bool ZArith.
Import ListNotations.
From Liquid.Common Require Import Assoc Result.
From Liquid.Lang Require Export Eval(value(..), env).
From Hoare.Lang Require Import Syntax.

Local Open Scope string_scope.

Definition store : Type := list (string * value).

Inductive stuck : Type :=
| SBounds (arr : list Z) (i : Z) (len : Z)
| SEmpty
| SAbsent (x : string)
| SType (what : string).

Inductive answer : Type :=
| Value (v : value) (σ : store)
| Timeout
| Stuck (why : stuck).

(** The reasons a typed program may still be stuck on: the
    preconditions of [get], [set] and [pop], which only the
    obligations exclude. *)
Definition bounds_or_empty (why : stuck) : Prop :=
  match why with SBounds _ _ _ | SEmpty => True | _ => False end.

Definition has_ty (v : value) (T : ty) : bool :=
  match v, T with
  | VInt _, TyInt | VBool _, TyBool | VUnit, TyUnit | VArr _, TyArr | VList _, TyList => true
  | _, _ => false
  end.

(** State variables are integers and arrays (plan, decision 5). *)
Definition state_ty (T : ty) : bool := match T with TyInt | TyArr => true | _ => false end.

Definition admissible (Δ : senv) (σ : store) : Prop :=
  forall x T, In (x, T) Δ -> exists v, assoc x σ = Some v /\ has_ty v T = true.

(** [σ'] agrees with [σ] outside [X]: the meaning of [modifies X]. *)
Definition agree_outside (X : list string) (σ σ' : store) : Prop :=
  forall y, ~ In y X -> assoc y σ' = assoc y σ.

(** ** Reading and writing *)

(** The value of the first binding of [x] replaced by [v]; [None] when
    [x] has no binding, since an update creates no key.  It is
    polymorphic in the values, so one function with one set of lemmas
    updates a state here ([store]) and the integers of a state of the
    heap variant (Heap/Eval.v). *)
Fixpoint assoc_update {A} (x : string) (v : A) (m : list (string * A)) : option (list (string * A)) :=
  match m with
  | [] => None
  | (y, w) :: m' =>
      if String.eqb x y then Some ((y, v) :: m')
      else match assoc_update x v m' with Some m'' => Some ((y, w) :: m'') | None => None end
  end.

Definition sread (σ : store) (x : string) : result stuck value :=
  match assoc x σ with Some v => Ok v | None => Err (SAbsent x) end.

Definition swrite (σ : store) (x : string) (v : value) : result stuck store :=
  match assoc_update x v σ with Some σ' => Ok σ' | None => Err (SAbsent x) end.

(** Lookup after an update. *)

Lemma assoc_update_eq : forall {A} x (v : A) m m', assoc_update x v m = Some m' -> assoc x m' = Some v.
Proof.
  intros A x v m. induction m as [|[y w] m IH]; intros m' H; cbn in H; [discriminate|].
  destruct (String.eqb_spec x y) as [->|Hne].
  - injection H as <-. apply assoc_cons_eq.
  - destruct (assoc_update x v m) as [m''|] eqn:E; [|discriminate].
    injection H as <-. rewrite assoc_cons_neq by exact Hne. apply IH. reflexivity.
Qed.

Lemma assoc_update_neq : forall {A} x (v : A) m m' y,
  assoc_update x v m = Some m' -> y <> x -> assoc y m' = assoc y m.
Proof.
  intros A x v m. induction m as [|[z w] m IH]; intros m' y H Hy; cbn in H; [discriminate|].
  destruct (String.eqb_spec x z) as [->|Hne].
  - injection H as <-. rewrite !assoc_cons_neq by exact Hy. reflexivity.
  - destruct (assoc_update x v m) as [m''|] eqn:E; [|discriminate].
    injection H as <-. cbn. destruct (String.eqb y z); [reflexivity|]. apply IH; auto.
Qed.

Lemma assoc_update_present : forall {A} x (v : A) m, assoc x m <> None -> exists m', assoc_update x v m = Some m'.
Proof.
  intros A x v m. induction m as [|[y w] m IH]; intros H; cbn in *; [contradiction|].
  destruct (String.eqb_spec x y) as [->|Hne]; [eauto|].
  destruct (IH H) as [m' ->]. eauto.
Qed.

Lemma sread_admissible : forall Δ σ x T, admissible Δ σ -> In (x, T) Δ ->
  exists v, sread σ x = Ok v /\ has_ty v T = true.
Proof.
  intros Δ σ x T Hσ Hx. destruct (Hσ x T Hx) as (v & Hv & HT).
  exists v. unfold sread. rewrite Hv. auto.
Qed.

(** A write of a value of the declared type keeps the state admissible. *)
Lemma swrite_admissible : forall Δ σ σ' x v, admissible Δ σ ->
  (forall T, In (x, T) Δ -> has_ty v T = true) ->
  swrite σ x v = Ok σ' -> admissible Δ σ'.
Proof.
  intros Δ σ σ' x v Hσ Hv H y T Hy. unfold swrite in H.
  destruct (assoc_update x v σ) as [σ''|] eqn:E; [|discriminate]. injection H as <-.
  destruct (String.eqb_spec y x) as [->|Hne].
  - exists v. split; [eapply assoc_update_eq; eauto | apply Hv; exact Hy].
  - rewrite (assoc_update_neq x v σ σ'' y E Hne). apply Hσ. exact Hy.
Qed.

(** ** Bound keys

    A check asks [has y l] of lecture 9; a proof reads that [y] is
    bound. *)

Lemma has_assoc : forall {A} y (l : list (string * A)), has y l = true -> assoc y l <> None.
Proof. intros A y l H E. apply has_false in E. congruence. Qed.

(** ** A lookup in a concatenation *)

Lemma assoc_app : forall {A} x (l1 l2 : list (string * A)),
  assoc x (l1 ++ l2)%list = match assoc x l1 with Some a => Some a | None => assoc x l2 end.
Proof.
  intros A x l1 l2. induction l1 as [|[y a] l1 IH]; cbn; [reflexivity | ].
  destruct (String.eqb x y); [reflexivity | exact IH].
Qed.

Lemma assoc_app_some : forall {A} x (l1 l2 : list (string * A)) a,
  assoc x l1 = Some a -> assoc x (l1 ++ l2)%list = Some a.
Proof. intros A x l1 l2 a H. rewrite assoc_app, H. reflexivity. Qed.

(** ** Maps that grow

    [extends E E']: [E'] keeps every binding of [E].  It is polymorphic
    in the values, as [assoc] is: the environment of the logic in the
    guarantee of algorithm 2 (HoareTy/Sound.v) and the typing context
    along a translated command (Vc/Source.v) both grow this way, by
    names that are fresh. *)

Definition extends {A} (E E' : list (string * A)) : Prop :=
  forall x v, assoc x E = Some v -> assoc x E' = Some v.

Lemma extends_refl : forall {A} (E : list (string * A)), extends E E.
Proof. intros A E x v H. exact H. Qed.

Lemma extends_trans : forall {A} (E1 E2 E3 : list (string * A)),
  extends E1 E2 -> extends E2 E3 -> extends E1 E3.
Proof. intros A E1 E2 E3 H12 H23 x v H. exact (H23 x v (H12 x v H)). Qed.

Lemma extends_cons : forall {A} (E : list (string * A)) x v, assoc x E = None -> extends E ((x, v) :: E).
Proof.
  intros A E x v Hx y w Hy. rewrite assoc_cons_neq; [exact Hy | intros ->; congruence].
Qed.

(** A name bound in [E] has the same binding in [E']. *)
Lemma extends_assoc : forall {A} (E E' : list (string * A)) x,
  extends E E' -> assoc x E <> None -> assoc x E' = assoc x E.
Proof.
  intros A E E' x H Hx. destruct (assoc x E) as [v | ] eqn:Ex; [exact (H x v Ex) | ].
  exfalso. apply Hx. reflexivity.
Qed.
