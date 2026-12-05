(** * Facts about the evaluator

    Those of lecture 9, with the state:

    - [evalFuel_mono]: an answer other than [Timeout] survives any
      increase of fuel, the final state included; in particular [Value]
      does ([evalFuel_value_mono]);
    - [eval_typed]: in a typed program, an environment of the declared
      types and a state admissible for Δ, a typed expression answers
      [Timeout], a [Value] of its type in an admissible state, or
      [Stuck] on the bounds of an array or on an empty array: no failure
      of typing and no absent state variable is reached;
    - [body_typed]: the same for the body of a procedure of the program
      run on arguments of the declared types;
    - an environment extended by a name fresh for [Γ] keeps the types of
      [Γ] ([env_ok_fresh]) and the values of the atoms typed in [Γ]
      ([eval_atoms_fresh]).

    The types of values are the boolean [has_ty] of Lang/Store.v, where
    lecture 9 has a [Prop]: the admissibility of a state is stated with
    it. *)

From Stdlib Require Import String List Bool ZArith Lia.
Import ListNotations.
From Liquid.Common Require Import Result Assoc.
From Liquid.Lang Require Import Eval(eval_atom, eval_atoms, eval_cmp, eval_cond, bind_params).
From Liquid.Lang Require Import Typing(tenv, atom_ty, atoms_ty, args_ok, cond_ok, ty_eqb_eq,
  args_ok_atoms_ty).
From Hoare.Lang Require Import Syntax Store Eval Typing.
From Hoare.HoareTy Require Import Spec.

(** ** Monotonicity in fuel *)

Lemma evalFuel_mono : forall k k' P σ ρ e a,
  k <= k' -> evalFuel k P σ ρ e = a -> a <> Timeout -> evalFuel k' P σ ρ e = a.
Proof.
  induction k as [|k IH]; intros k' P σ ρ e a Hle H Ha; cbn in H; [congruence | ].
  destruct k' as [|k']; [lia | ]. cbn.
  destruct e as [a0 | x p args e' | x f args gs e' | x y e' | y a0 e' | c e1 e2].
  - exact H.
  - destruct (eval_atoms ρ args) as [vs | ]; [ | exact H].
    destruct (eval_prim p vs); [ | exact H]. apply IH; auto. lia.
  - destruct (find_fun f P) as [fd | ]; [ | exact H].
    destruct (eval_atoms ρ args) as [vs | ]; [ | exact H].
    destruct (bind_params (fd_params fd) vs) as [ρf | ]; [ | exact H].
    destruct (evalFuel k P σ ρf (fd_body fd)) as [v σ1 | | why] eqn:Eb.
    + rewrite (IH k' P σ ρf (fd_body fd) (Value v σ1)); [ | lia | exact Eb | discriminate].
      apply IH; auto. lia.
    + congruence.
    + rewrite (IH k' P σ ρf (fd_body fd) (Stuck why)); [exact H | lia | exact Eb | discriminate].
  - destruct (sread σ y); [ | exact H]. apply IH; auto. lia.
  - destruct (eval_atom ρ a0) as [v | ]; [ | exact H].
    destruct (swrite σ y v); [ | exact H]. apply IH; auto. lia.
  - destruct (eval_cond ρ c) as [[|] | ]; [ | | exact H]; apply IH; auto; lia.
Qed.

Corollary evalFuel_value_mono : forall k k' P σ ρ e v σ',
  k <= k' -> evalFuel k P σ ρ e = Value v σ' -> evalFuel k' P σ ρ e = Value v σ'.
Proof. intros. eapply evalFuel_mono; eauto. discriminate. Qed.

(** ** No failure of typing *)

Definition env_ok (ρ : env) (Γ : tenv) : Prop :=
  forall x T, assoc x Γ = Some T -> exists v, assoc x ρ = Some v /\ has_ty v T = true.

Definition typed_answer (Δ : senv) (a : answer) (T : ty) : Prop :=
  match a with
  | Value v σ' => has_ty v T = true /\ admissible Δ σ'
  | Timeout => True
  | Stuck why => bounds_or_empty why
  end.

Lemma env_ok_cons : forall ρ Γ x v T, env_ok ρ Γ -> has_ty v T = true -> env_ok ((x, v) :: ρ) ((x, T) :: Γ).
Proof.
  intros ρ Γ x v T H Hv y U Hy. cbn in *.
  destruct (String.eqb y x); [injection Hy as <-; eauto | auto].
Qed.

Lemma env_ok_fresh : forall Γ ρ x v, assoc x Γ = None -> env_ok ρ Γ -> env_ok ((x, v) :: ρ) Γ.
Proof.
  intros Γ ρ x v Hx H y T Hy. rewrite assoc_cons_neq; [exact (H y T Hy) | ].
  intros ->. rewrite Hx in Hy. discriminate.
Qed.

Lemma eval_atom_typed : forall ρ Γ a T, env_ok ρ Γ -> atom_ty Γ a = Some T ->
  exists v, eval_atom ρ a = Some v /\ has_ty v T = true.
Proof.
  intros ρ Γ a T H Ha. destruct a; cbn in *; try (injection Ha as <-; eexists; split; reflexivity).
  exact (H x T Ha).
Qed.

Lemma eval_atoms_typed : forall ρ Γ args Ts, env_ok ρ Γ -> atoms_ty Γ args = Some Ts ->
  exists vs, eval_atoms ρ args = Some vs /\ Forall2 (fun v T => has_ty v T = true) vs Ts.
Proof.
  intros ρ Γ args. induction args as [|a args IH]; intros Ts H Ha; cbn in *.
  - injection Ha as <-. exists []. split; [reflexivity | constructor].
  - destruct (atom_ty Γ a) as [T | ] eqn:Ea; [ | discriminate Ha].
    destruct (atoms_ty Γ args) as [Ts' | ] eqn:Eas; [ | discriminate Ha].
    injection Ha as <-.
    destruct (eval_atom_typed ρ Γ a T H Ea) as (v & -> & Hv).
    destruct (IH Ts' H eq_refl) as (vs & -> & Hvs).
    exists (v :: vs). split; [reflexivity | constructor; auto].
Qed.

Lemma eval_atoms_fresh : forall Γ ρ x v args Ts,
  assoc x Γ = None -> atoms_ty Γ args = Some Ts -> eval_atoms ((x, v) :: ρ) args = eval_atoms ρ args.
Proof.
  intros Γ ρ x v args. induction args as [|a args IH]; intros Ts Hx Ha; cbn in *; [reflexivity | ].
  destruct (atom_ty Γ a) as [T | ] eqn:Ea; [ | discriminate].
  destruct (atoms_ty Γ args) as [Ts' | ]; [ | discriminate].
  rewrite (IH Ts' Hx eq_refl).
  assert (E : eval_atom ((x, v) :: ρ) a = eval_atom ρ a).
  { destruct a; cbn in Ea |- *; try reflexivity. apply assoc_cons_neq. intros ->. congruence. }
  now rewrite E.
Qed.

(** Typed atoms passed to a function give typed arguments. *)
Lemma vals_typed_of_tys : forall ps vs,
  Forall2 (fun v T => has_ty v T = true) vs (map snd ps) -> vals_typed ps vs.
Proof.
  intros ps. induction ps as [|p ps IH]; intros vs H; cbn in H.
  - inversion H; subst. constructor.
  - inversion H as [|v U vs' Us Hv Hvs]; subst. constructor; [exact Hv | exact (IH vs' Hvs)].
Qed.

Lemma bind_params_typed : forall ps vs, vals_typed ps vs ->
  exists ρ, bind_params ps vs = Some ρ /\ env_ok ρ ps.
Proof.
  intros ps vs H. induction H as [|[x T] v ps vs Hv _ (ρ & Hρ & Hok)]; cbn.
  - exists []. split; [reflexivity | ]. intros y U Hy. discriminate Hy.
  - rewrite Hρ. exists ((x, v) :: ρ). split; [reflexivity | ]. apply env_ok_cons; auto.
Qed.

Lemma eval_prim_typed : forall p vs, Forall2 (fun v T => has_ty v T = true) vs (fst (prim_sig p)) ->
  (exists v, eval_prim p vs = Ok v /\ has_ty v (snd (prim_sig p)) = true) \/
  (exists why, eval_prim p vs = Err why /\ bounds_or_empty why).
Proof.
  intros p vs H. destruct p; cbn in H;
    repeat match goal with
           | H : Forall2 _ _ (_ :: _) |- _ => inversion H; subst; clear H
           | H : Forall2 _ _ [] |- _ => inversion H; subst; clear H
           end;
    repeat match goal with
           | v : value |- _ => destruct v; cbn in *; try discriminate
           end; cbn.
  all: try (left; eexists; split; reflexivity).
  all: unfold get_at, set_at, pop_last;
    lazymatch goal with
    | |- context [in_bounds ?l ?i] => destruct (in_bounds l i)
    | l : list Z |- _ => destruct l
    end;
    first [left; eexists; split; reflexivity | right; eexists; split; [reflexivity | exact I]].
Qed.

Lemma eval_cond_typed : forall ρ Γ c, env_ok ρ Γ -> cond_ok Γ c = true -> exists b, eval_cond ρ c = Some b.
Proof.
  intros ρ Γ c H Hc. destruct c as [a | c a1 a2]; cbn in Hc; apply args_ok_atoms_ty in Hc; cbn in Hc.
  - destruct (atom_ty Γ a) as [T | ] eqn:Ea; [ | discriminate Hc]. injection Hc as ->.
    destruct (eval_atom_typed ρ Γ a TyBool H Ea) as (v & E & Hv).
    destruct v; cbn in Hv; try discriminate Hv. cbn. rewrite E. eauto.
  - destruct (atom_ty Γ a1) as [T1 | ] eqn:E1; [ | discriminate Hc].
    destruct (atom_ty Γ a2) as [T2 | ] eqn:E2; [ | discriminate Hc].
    injection Hc as -> ->.
    destruct (eval_atom_typed ρ Γ a1 TyInt H E1) as (v1 & F1 & Hv1).
    destruct (eval_atom_typed ρ Γ a2 TyInt H E2) as (v2 & F2 & Hv2).
    destruct v1; cbn in Hv1; try discriminate Hv1.
    destruct v2; cbn in Hv2; try discriminate Hv2.
    cbn. rewrite F1, F2. eauto.
Qed.

(** A write of a value of the declared type into an admissible state
    succeeds, and the state stays admissible. *)
Lemma swrite_typed : forall Δ σ y T v, NoDup (map fst Δ) -> admissible Δ σ ->
  assoc y Δ = Some T -> has_ty v T = true -> exists σ', swrite σ y v = Ok σ' /\ admissible Δ σ'.
Proof.
  intros Δ σ y T v Hnd Hσ Hy Hv.
  destruct (Hσ y T (assoc_some_In _ _ _ Hy)) as (w & Hw & _).
  destruct (assoc_update_present y v σ) as (σ' & E); [congruence | ].
  assert (Hs : swrite σ y v = Ok σ') by (unfold swrite; rewrite E; reflexivity).
  exists σ'. split; [exact Hs | ]. eapply swrite_admissible; [exact Hσ | | exact Hs].
  intros T' HT'. rewrite (nodup_in_assoc Δ y T' Hnd HT') in Hy. injection Hy as ->. exact Hv.
Qed.

Theorem eval_typed : forall k m P Sp Δ inproc G ρ Γ σ e T,
  ty_prog m Δ Sp P = Ok tt -> env_ok ρ Γ -> admissible Δ σ ->
  ty_expr m P Sp Δ inproc G Γ e = Ok T -> typed_answer Δ (evalFuel k P σ ρ e) T.
Proof.
  induction k as [|k IH]; intros m P Sp Δ inproc G ρ Γ σ e T HP Hρ Hσ He; [exact I | ].
  destruct (ty_prog_parts m Δ Sp P HP) as (HΔ & _ & Hfuns).
  destruct e as [a | x p args e' | x f args gs e' | x y e' | y a e' | c e1 e2]; cbn in He |- *.
  - destruct (atom_ty Γ a) as [T' | ] eqn:Ea; [ | discriminate He]. injection He as <-.
    destruct (eval_atom_typed ρ Γ a T' Hρ Ea) as (v & -> & Hv). split; assumption.
  - bind_in He u1 H1. bind_in He u2 H2.
    apply require_ok, args_ok_atoms_ty in H1.
    destruct (eval_atoms_typed ρ Γ args _ Hρ H1) as (vs & -> & Hvs).
    destruct (eval_prim_typed p vs Hvs) as [(v & -> & Hv) | (why & -> & Hwhy)].
    + eapply IH; [exact HP | apply env_ok_cons; eauto | exact Hσ | exact He].
    + exact Hwhy.
  - destruct (find_fun f P) as [fd | ] eqn:Ef; [ | discriminate He].
    bind_in He u1 H1. bind_in He u2 H2. bind_in He u3 H3. bind_in He u4 H4.
    apply require_ok, args_ok_atoms_ty in H1.
    destruct (eval_atoms_typed ρ Γ args _ Hρ H1) as (vs & -> & Hvs).
    destruct (bind_params_typed (fd_params fd) vs (vals_typed_of_tys _ _ Hvs)) as (ρf & -> & Hρf).
    pose proof (ty_fun_body m P Sp Δ fd (Hfuns fd (find_fun_in _ _ _ Ef))) as Hb.
    pose proof (IH m P Sp Δ true _ ρf (fd_params fd) σ (fd_body fd) (fd_ret fd) HP Hρf Hσ Hb) as Hans.
    destruct (evalFuel k P σ ρf (fd_body fd)) as [v σ1 | | why]; cbn in Hans |- *.
    + destruct Hans as [Hv Hσ1].
      eapply IH; [exact HP | apply env_ok_cons; eauto | exact Hσ1 | exact He].
    + exact I.
    + exact Hans.
  - destruct (assoc y Δ) as [Ty | ] eqn:Ey; [ | discriminate He].
    bind_in He u1 H1.
    destruct (sread_admissible Δ σ y Ty Hσ (assoc_some_In _ _ _ Ey)) as (v & -> & Hv).
    eapply IH; [exact HP | apply env_ok_cons; eauto | exact Hσ | exact He].
  - destruct (assoc y Δ) as [Ty | ] eqn:Ey; [ | discriminate He].
    bind_in He u1 H1. apply require_ok, args_ok_atoms_ty in H1. cbn in H1.
    destruct (atom_ty Γ a) as [Ta | ] eqn:Ea; [ | discriminate H1]. injection H1 as ->.
    destruct (eval_atom_typed ρ Γ a Ty Hρ Ea) as (v & -> & Hv).
    destruct (swrite_typed Δ σ y Ty v (delta_ok_nodup Δ HΔ) Hσ Ey Hv) as (σ1 & -> & Hσ1).
    eapply IH; [exact HP | exact Hρ | exact Hσ1 | exact He].
  - bind_in He u1 H1. bind_in He T1 HT1. bind_in He T2 HT2. bind_in He u2 H2.
    injection He as <-.
    destruct (eval_cond_typed ρ Γ c Hρ (require_ok _ _ _ H1)) as (b & ->).
    apply require_ok, ty_eqb_eq in H2. subst T2.
    destruct b; eapply IH; eauto.
Qed.

(** The body of a procedure of a typed program, run on arguments of
    the declared types from an admissible state. *)
Lemma body_typed : forall m Δ Sp P fd vs σ k,
  ty_prog m Δ Sp P = Ok tt -> In fd P -> vals_typed (fd_params fd) vs -> admissible Δ σ ->
  find_fun (fd_name fd) P = Some fd /\
  exists ρ, bind_params (fd_params fd) vs = Some ρ /\
            typed_answer Δ (evalFuel k P σ ρ (fd_body fd)) (fd_ret fd).
Proof.
  intros m Δ Sp P fd vs σ k HP Hin Hvs Hσ.
  destruct (ty_prog_parts m Δ Sp P HP) as (_ & Hnd & Hfuns).
  split; [exact (find_fun_self P fd Hnd Hin) | ].
  destruct (bind_params_typed _ _ Hvs) as (ρ & Eρ & Hρ).
  exists ρ. split; [exact Eρ | ].
  eapply eval_typed; [exact HP | exact Hρ | exact Hσ | ]. apply ty_fun_body, Hfuns, Hin.
Qed.
