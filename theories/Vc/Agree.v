(** * The agreement of the two algorithms: tools

    [agree_at] of Vc/AgreeSpec.v, applied to the implementations, is the
    contract [agree_obligations] of Contracts.v at one program, the one
    definition both use: if the numbered program is admissible ([source_ok] of
    Vc/Check.v: the calls name procedures of the table, the invariants
    are over their source scopes, no read in a condition, the
    translation checks), the
    obligations of algorithm 1 are all valid exactly when those of
    algorithm 2 on the translation are, and the checks of [modifies]
    agree.  The milestone proves it for the two examples of
    Examples/ReadCall.v, stage 6 for a procedure with a loop and ghost
    parameters in Examples/ProcLoop.v, each at every pre- and
    postcondition of the main triple; the theorem for every program
    comes after the extraction (plan, order of work, step 8).

    The tools:

    - [all_valid] of Logic/Valid.v, through [++], [::] and [emit]: an
      obligation that [emit] drops has the goal [true] and is valid;
    - [valid_transfer]: one obligation is valid when another is, if every
      valuation of the hypotheses of the second gives one of the first
      whose goal carries over.  The valuations of the two algorithms
      differ in the names they bind: algorithm 2 binds the [let] names of
      the translation, algorithm 1 substitutes terms for them.  A
      valuation of algorithm 2 that satisfies its hypotheses gives every
      [let] name the value of the term algorithm 1 put in its place (the
      invariant of the plan); one of algorithm 1 is extended by these
      values ([vset_int], [vset_len]);
    - [scoped_agree]: a formula over Δ has the same value in two
      valuations that agree on Δ, so the pre- and postcondition of the
      main triple, unknown formulas, carry over;
    - [typed_client_scoped]: they are over Δ when the client of the
      translation checks, and so when the program is admissible
      ([accepted_scoped]). *)

From Stdlib Require Import String List Bool ZArith Lia Setoid.
Import ListNotations.
From Liquid.Common Require Import Result.
From Liquid.Logic Require Import Formula Subst Obligation.
From Liquid.Refine Require Import Spec(scope_of, names_of, names_len, extend).
From Liquid.Refine Require Import Wp(emit).
From Hoare.Logic Require Import Valid.
From Hoare.Lang Require Import Names Syntax Typing.
From Hoare.HoareTy Require Import Spec Gen Check.
From Hoare.While Require Import Syntax Number Translate.
From Hoare.Vc Require Import Check AgreeSpec.

Local Open Scope Z_scope.
Local Open Scope list_scope.

(** ** Lists of obligations *)

Lemma all_valid_nil : all_valid [] <-> True.
Proof. split; [auto | intros _ ob []]. Qed.

Lemma all_valid_cons : forall ob obs, all_valid (ob :: obs) <-> valid ob /\ all_valid obs.
Proof.
  intros ob obs. unfold all_valid. split.
  - intros H. split; [apply H; now left | intros ob' Hin; apply H; now right].
  - intros [H1 H2] ob' [<- | Hin]; auto.
Qed.

Lemma all_valid_app : forall obs1 obs2, all_valid (obs1 ++ obs2) <-> all_valid obs1 /\ all_valid obs2.
Proof.
  intros obs1 obs2. unfold all_valid. split.
  - intros H. split; intros ob Hin; apply H, in_or_app; auto.
  - intros [H1 H2] ob Hin. apply in_app_or in Hin as [Hin | Hin]; auto.
Qed.

Lemma all_valid_emit : forall l H g, all_valid (emit l H g) <-> valid (mkOb l H g).
Proof.
  intros l H g. unfold emit. destruct (is_ftrue g) eqn:E.
  - split; [intros _ | intros _; apply all_valid_nil; exact I].
    intros ki ρ _ _. exact (is_ftrue_holds ki ρ g E).
  - rewrite all_valid_cons, all_valid_nil. tauto.
Qed.

(** ** One obligation from another *)

Lemma valid_transfer : forall l1 H1 g1 l2 H2 g2,
  (forall ki ρ, lens_nonneg ρ -> Forall (holds ki ρ) H2 ->
     exists ρ', lens_nonneg ρ' /\ Forall (holds ki ρ') H1 /\ (holds ki ρ' g1 -> holds ki ρ g2)) ->
  valid (mkOb l1 H1 g1) -> valid (mkOb l2 H2 g2).
Proof.
  intros l1 H1 g1 l2 H2 g2 Ht Hv ki ρ Hl Hh. cbn in Hh |- *.
  destruct (Ht ki ρ Hl Hh) as (ρ' & Hl' & Hh' & Hg). apply Hg. exact (Hv ki ρ' Hl' Hh').
Qed.

(** ** Valuations *)

Definition vset_int (ρ : valuation) (x : string) (z : Z) : valuation :=
  mkVal (fun y => if String.eqb y x then z else vint ρ y) (vbool ρ) (vlen ρ).

Definition vset_len (ρ : valuation) (a : string) (z : Z) : valuation :=
  mkVal (vint ρ) (vbool ρ) (fun b => if String.eqb b a then z else vlen ρ b).

Lemma vset_int_nonneg : forall ρ x z, lens_nonneg ρ -> lens_nonneg (vset_int ρ x z).
Proof. intros ρ x z H a. exact (H a). Qed.

Lemma vset_len_nonneg : forall ρ a z, lens_nonneg ρ -> 0 <= z -> lens_nonneg (vset_len ρ a z).
Proof. intros ρ a z H Hz b. cbn. destruct (String.eqb b a); auto. Qed.

(** ** Formulas over Δ *)

Definition agree_delta (Δ : senv) (ρ1 ρ2 : valuation) : Prop :=
  agree_on (names_of TyInt Δ) (names_of TyBool Δ) (names_len Δ) ρ1 ρ2.

Lemma scoped_agree : forall Δ p ρ1 ρ2 ki,
  formula_ok [] (scope_of Δ) p = true -> agree_delta Δ ρ1 ρ2 -> holds ki ρ1 p <-> holds ki ρ2 p.
Proof.
  intros Δ p ρ1 ρ2 ki Hp (Hx & Hb & Ha). apply holds_agree.
  unfold formula_ok in Hp. cbn in Hp.
  apply andb_prop in Hp as [Hp _]. apply andb_prop in Hp as [Hp Hl].
  apply andb_prop in Hp as [Hv Hbv].
  rewrite subset_In in Hv, Hbv, Hl.
  split; [ | split]; intros y Hy; [apply Hx, Hv | apply Hb, Hbv | apply Ha, Hl]; exact Hy.
Qed.

Lemma In_fold_extend : forall φ H p, In p (fold_left extend φ H) -> In p H \/ In p φ.
Proof.
  induction φ as [|q φ IH]; intros H p Hin; cbn in Hin; [now left | ].
  apply IH in Hin as [Hin | Hin]; [ | right; now right].
  unfold extend in Hin. destruct (is_ftrue q); [now left | ].
  apply in_app_or in Hin as [Hin | [<- | []]]; [now left | right; now left].
Qed.

(** The hypotheses of a precondition over Δ carry over. *)
Lemma pre_agree : forall Δ φ ρ1 ρ2 ki,
  forallb (formula_ok [] (scope_of Δ)) φ = true -> agree_delta Δ ρ1 ρ2 ->
  Forall (holds ki ρ1) (fold_left extend φ []) -> Forall (holds ki ρ2) (fold_left extend φ []).
Proof.
  intros Δ φ ρ1 ρ2 ki Hφ Hag H. rewrite Forall_forall in H |- *. intros p Hin.
  pose proof Hin as Hin'. apply In_fold_extend in Hin' as [[] | Hin'].
  rewrite forallb_forall in Hφ.
  apply (scoped_agree Δ p ρ1 ρ2 ki (Hφ p Hin') Hag). exact (H p Hin).
Qed.

Lemma typed_client_scoped : forall m Δ Sp P cl,
  typed_client m Δ Sp P cl = true -> client_scoped Δ cl = true.
Proof.
  intros m Δ Sp P cl H. unfold typed_client, ty_client in H.
  destruct (client_scoped Δ cl); [reflexivity | discriminate H].
Qed.

(** The pre- and postcondition of the main triple are over Δ when the
    program is admissible: the translated client checks. *)
Lemma accepted_scoped : forall W, source_ok W = Ok tt ->
  forallb (formula_ok [] (scope_of (w_delta W))) (w_pre W) = true /\
  formula_ok [] (scope_of (w_delta W)) (w_post W) = true.
Proof.
  intros W Hs. destruct (source_ok_parts W Hs) as (_ & _ & _ & _ & _ & H & _).
  apply typed_client_scoped in H. unfold client_scoped in H. cbn in H.
  apply andb_prop in H. exact H.
Qed.

Lemma and_True_l : forall P : Prop, True /\ P <-> P.
Proof. tauto. Qed.

Lemma and_True_r : forall P : Prop, P /\ True <-> P.
Proof. tauto. Qed.

Lemma Forall_snoc : forall {A} (P : A -> Prop) l x, Forall P (l ++ [x]) <-> Forall P l /\ P x.
Proof.
  intros A P l x. rewrite Forall_app. split; intros [H1 H2]; split; auto. now inversion H2.
Qed.

(** ** Tactics for one program

    [norm_obs] takes the premise of [agree_at], keeps the scopes of the
    pre- and postcondition as [Hφ] and [Hψ], computes both lists of
    obligations and turns [all_valid] into a flat conjunction of
    [valid], without [True].
    [transfer H] starts [valid_transfer] from [H], with the valuation [ρ]
    of the obligation to prove and its hypotheses split into [Hh]; the
    valuation of [H] is given next by [exists].  [goal_subst Hψ] carries
    a substituted postcondition over Δ, and [agree_tac] proves that two
    valuations agree on a concrete Δ.

    [conjs] splits the conjunction of obligations without entering
    [valid], which [split] would.  [nonneg Hl] proves that a valuation
    built from [ρ] by [vset_int] and [vset_len] keeps the lengths
    non-negative; [all_hold] proves the hypotheses of the other side one
    at a time by [lia], without the backtracking of [constructor];
    [direct] proves an obligation valid on its own. *)

Ltac agree_tac :=
  unfold agree_delta, agree_on; cbn;
  repeat split; intros ? Hv; repeat (destruct Hv as [<- | Hv]); try contradiction; cbn; lia.

Ltac norm_obs :=
  let Hacc := fresh "Hacc" in
  intros Hacc; destruct (accepted_scoped _ Hacc) as [Hφ Hψ]; clear Hacc; cbn in Hφ, Hψ;
  cbn -[all_valid emit]; unfold ret_goal; cbn -[all_valid emit];
  rewrite ?all_valid_app, ?all_valid_cons, ?all_valid_nil, ?all_valid_emit,
    ?and_True_l, ?and_True_r, ?and_assoc.

Ltac transfer H :=
  eapply valid_transfer; [ | exact H]; intros ki ρ Hl Hh; cbn [ob_hyps] in Hh;
  rewrite ?Forall_snoc in Hh.

Ltac hyps_of Hh := rewrite ?Forall_cons_iff in Hh; cbn [holds teval vint vlen vset_int vset_len] in Hh.

Ltac goal_subst Hψ :=
  let Hg := fresh "Hg" in
  intros Hg; rewrite ?holds_subst in *; refine (proj1 (scoped_agree _ _ _ _ _ Hψ _) Hg); agree_tac.

Ltac conjs := repeat match goal with |- _ /\ _ => split end.

Ltac nonneg Hl :=
  repeat first [apply vset_int_nonneg | apply vset_len_nonneg]; try exact Hl; try apply Hl; cbn; try lia.

Ltac all_hold := repeat (apply Forall_cons; [cbn; lia | ]); apply Forall_nil.

Ltac direct := intros ki ρ Hl Hh; cbn [ob_hyps ob_goal] in Hh |- *; hyps_of Hh; cbn; intuition lia.
