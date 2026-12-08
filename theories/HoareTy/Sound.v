(** * The operational guarantee of algorithm 2

    Stage 4.  A program accepted by algorithm 2 — typed, its contracts
    in scope, its [modifies] checked, every obligation valid — keeps its
    contracts when it runs: a procedure started on typed arguments in an
    admissible state, for any typed values of its ghost parameters under
    which the precondition holds, times out or returns with the
    postcondition and the variables outside [modifies] unchanged
    ([fun_sound]); it is never stuck.  The same for a client
    ([client_sound]).

    The proof is the one of lecture 9 (Refine/Sound.v) with a state:
    one induction on fuel proves the statement for procedures ([fun_ok])
    and for expressions ([expr_ok]) together, the first at fuel [k]
    serving the calls of the second at fuel [k + 1].  New is the
    invariant of the walk of [gen] ([inv]).

    The evaluator keeps an environment ρ of the [let] names and a state
    σ.  The logic speaks of more names: the state on entry, the ghost
    parameters, the copies [r.y] of the calls.  So the proof keeps an
    environment [E] of the logic beside ρ:

    - [E] agrees with ρ on the typed names;
    - the value in [E] of the current name μ(y) of a state variable is
      the value of [y] in σ;
    - [E] extends the environment [B] of the entry — the parameters,
      the ghost parameters, the state on entry under the names of Δ —
      and only grows: a [let] adds its name, a call adds the name of its
      result and the copies [r.y] with the state after the call.  A new
      name is not bound before ([dom_ok]: the names bound in [E] are
      typed names, state variables, ghost parameters and copies of
      typed names; stage 0 keeps the forms apart).

    The hypotheses φ hold in [E] and in every extension of it
    ([holds_in]), so no scope of φ is tracked.  At [return] the goal
    ψ[a/ν, μ(x)/x, x/old.x] holds in [E]; by [post_hold] of Env.v this
    is ψ in any environment [F] that reads ν as the result, the state
    variables in the final state, [old.x] and the other names of ψ in
    [B] ([ret_view]).  The top level instantiates [F] with the
    environment of the postcondition (Spec.v). *)

From Stdlib Require Import String List Bool ZArith Lia.
Import ListNotations.
From Liquid.Common Require Import Result Assoc.
From Liquid.Logic Require Import Formula Subst Obligation.
From Liquid.Lang Require Import Typing(nu, tenv, atom_ty, ty_eqb_eq, args_ok_atoms_ty).
From Liquid.Lang Require Import Eval(eval_atom, eval_atoms, eval_cond, bind_params).
From Liquid.Refine Require Import Env(hold, scoped, scoped_names, scoped_mono, holds_assoc_agree,
  extend_Forall, fold_extend_Forall).
From Liquid.Refine Require Import Spec(atom_type, cond_formula, extend, pre_inst, post_inst, res_subst).
From Liquid.Refine Require Import Sound(emit_hold).
From Liquid.Refine Require Import Check(client_scope).
From Hoare.Logic Require Import Valid.
From Hoare.Lang Require Import Names Syntax Store Typing Eval EvalFacts.
From Hoare.HoareTy Require Import Spec Gen Env Check.

Lemma var_ok_let : forall m z, var_ok z = true -> let_ok m z = true.
Proof.
  intros m z H. destruct (var_ok_parts z H) as (Hp & Hr & _).
  unfold let_ok. rewrite (classify_plain z Hp), Hr. reflexivity.
Qed.

Lemma let_ok_class : forall m x, let_ok m x = true ->
  (forall r y, classify x <> KCopy r y) /\ (forall y, classify x <> KGh y).
Proof.
  intros m x H. unfold let_ok in H. destruct (classify x); try discriminate H; split; intros; discriminate.
Qed.

Section Guarantee.
  Variable m : mode.
  Variable Δ : senv.
  Variable Sp : hspec.
  Variable P : prog.
  Hypothesis HP : ty_prog m Δ Sp P = Ok tt.
  Hypothesis HS : spec_ok Δ Sp P = true.
  Hypothesis HM : mods_ok Sp P = true.
  Hypothesis Hvalid : all_valid (prog_obligations Δ Sp P).

  Local Notation HΔ := (proj1 (ty_prog_parts m Δ Sp P HP)).

  (** What acceptance says of one procedure. *)
  Lemma fun_facts : forall fd, In fd P ->
    params_ok Δ (fd_params fd) = true /\
    ghosts_ok Δ (hc_ghost (hcontract_of Sp (fd_name fd))) = true /\
    ty_expr m P Sp Δ true (hc_ghost (hcontract_of Sp (fd_name fd))) (fd_params fd) (fd_body fd)
      = Ok (fd_ret fd) /\
    hcontract_ok Δ (fd_params fd) (fd_ret fd) (hcontract_of Sp (fd_name fd)) = true /\
    writes_within Sp (hc_mod (hcontract_of Sp (fd_name fd))) (fd_body fd) = true /\
    all_valid (fun_obligations Δ Sp P fd).
  Proof.
    intros fd Hin.
    destruct (ty_prog_parts m Δ Sp P HP) as (_ & _ & Hfuns).
    pose proof (Hfuns fd Hin) as Hf. pose proof (ty_fun_body m P Sp Δ fd Hf) as Hb.
    unfold ty_fun in Hf. bind_in Hf u1 H1. bind_in Hf u2 H2. bind_in Hf u3 H3.
    apply require_ok in H1, H3.
    destruct (spec_ok_parts Δ Sp P HS) as (_ & _ & HS3).
    pose proof HM as HM'. unfold mods_ok in HM'. rewrite forallb_forall in HM'.
    split; [exact H1 | ]. split; [exact H3 | ]. split; [exact Hb | ].
    split; [exact (HS3 fd Hin) | ]. split; [exact (HM' fd Hin) | ].
    intros ob Hob. apply Hvalid. unfold prog_obligations. apply in_flat_map. exists fd. split; assumption.
  Qed.

  (** ** The invariant *)

  (** The hypotheses hold in [E] and in every extension of it. *)
  Definition holds_in (E : env) (φ : list formula) : Prop := forall E', extends E E' -> Forall (hold E') φ.

  (** The names bound in [E]. *)
  Definition dom_ok (Γ : tenv) (E : env) : Prop :=
    forall z, assoc z E <> None ->
      assoc z Γ <> None \/ assoc z Δ <> None \/ (exists y, classify z = KGh y) \/
      (exists r y, classify z = KCopy r y /\ assoc r Γ <> None).

  Record inv (B : env) (Γ : tenv) (μ : cur) (ρ : env) (σ : store) (E : env) : Prop := mkInv {
    inv_env : env_ok ρ Γ;
    inv_agree : forall x, assoc x Γ <> None -> assoc x E = assoc x ρ;
    inv_dom : dom_ok Γ E;
    inv_let : forall x, assoc x Γ <> None -> let_ok m x = true;
    inv_state : forall y T, assoc y Δ = Some T -> eval_atom E (cur_get μ y) = assoc y σ;
    inv_adm : admissible Δ σ;
    inv_base : extends B E
  }.

  (** The environment of the entry: it binds the state variables and
      the ghost parameters [G] of the enclosing procedure to typed
      values, and the names Ξ of the postcondition outside the state. *)
  Record base_ok (G Ξ : list (string * ty)) (B : env) : Prop := mkBase {
    base_delta : forall y U, assoc y Δ = Some U -> exists w, assoc y B = Some w /\ has_ty w U = true;
    base_ghost : forall g U, assoc g G = Some U -> exists w, assoc g B = Some w /\ has_ty w U = true;
    base_xi : forall z, In z (map fst Ξ) -> xi_ok Δ z /\ assoc z B <> None
  }.

  (** An environment that reads a postcondition at a return. *)
  Definition ret_view (Ξ : list (string * ty)) (B : env) (v : value) (σ' : store) (F : env) : Prop :=
    assoc nu F = Some v /\
    (forall y U, assoc y Δ = Some U -> assoc y F = assoc y σ') /\
    (forall y U, assoc y Δ = Some U -> assoc (old_name y) F = assoc y B) /\
    (forall z, In z (map fst Ξ) -> assoc z F = assoc z B).

  Definition expr_ans (Ξ : list (string * ty)) (B : env) (X : list string) (e : expr) (ψ : formula)
    (σ : store) (a : answer) : Prop :=
    match a with
    | Value v σ' =>
        (writes_within Sp X e = true -> agree_outside X σ σ') /\
        (forall F, ret_view Ξ B v σ' F -> hold F ψ)
    | Timeout => True
    | Stuck _ => False
    end.

  Definition fun_ok (k : nat) : Prop :=
    forall fd vs gvs σ ρf, In fd P ->
      vals_typed (fd_params fd) vs -> vals_typed (hc_ghost (hcontract_of Sp (fd_name fd))) gvs ->
      bind_params (fd_params fd) vs = Some ρf ->
      admissible Δ σ -> pre_holds (hcontract_of Sp (fd_name fd)) (fd_params fd) vs gvs σ ->
      match evalFuel k P σ ρf (fd_body fd) with
      | Value v σ' =>
          post_holds (hcontract_of Sp (fd_name fd)) (fd_params fd) vs gvs v σ σ' /\
          agree_outside (hc_mod (hcontract_of Sp (fd_name fd))) σ σ'
      | Timeout => True
      | Stuck _ => False
      end.

  Definition expr_ok (k : nat) : Prop :=
    forall scope inproc G Ξ B X Γ μ φ e ψ T ρ σ E,
      base_ok G Ξ B ->
      ty_expr m P Sp Δ inproc G Γ e = Ok T ->
      scoped ((nu, T) :: Ξ ++ Δ ++ old_ctx Δ) ψ ->
      inv B Γ μ ρ σ E -> holds_in E φ ->
      all_valid (gen P Sp Δ scope Γ μ φ e ψ) ->
      expr_ans Ξ B X e ψ σ (evalFuel k P σ ρ e).

  (** The rest of an expression, run from a later state. *)
  Lemma expr_ans_step : forall Ξ B X e e' ψ σ σ1 a,
    (writes_within Sp X e = true -> writes_within Sp X e' = true /\ agree_outside X σ σ1) ->
    expr_ans Ξ B X e' ψ σ1 a -> expr_ans Ξ B X e ψ σ a.
  Proof.
    intros Ξ B X e e' ψ σ σ1 a H Ha. destruct a as [v σ' | | why]; cbn in *; auto.
    destruct Ha as [H1 H2]. split; [ | exact H2].
    intros Hw. destruct (H Hw) as [Hw' Hag]. intros y Hy. rewrite (H1 Hw' y Hy). apply Hag, Hy.
  Qed.

  Lemma agree_refl : forall X σ, agree_outside X σ σ.
  Proof. intros X σ y _. reflexivity. Qed.

  (** ** New names *)

  (** A name that may be bound is not bound yet. *)
  Lemma fresh_unbound : forall B Γ μ ρ σ E x, inv B Γ μ ρ σ E -> fresh_ok m Δ Γ x = true -> assoc x E = None.
  Proof.
    intros B Γ μ ρ σ E x Hinv Hx. destruct (fresh_ok_inv m Δ Γ x Hx) as (Hl & HΓ & HD).
    destruct (let_ok_class m x Hl) as [Hc1 Hc2].
    destruct (assoc x E) as [w | ] eqn:Ex; [exfalso | reflexivity].
    assert (Hb : assoc x E <> None) by congruence.
    destruct (inv_dom _ _ _ _ _ _ Hinv x Hb) as [H | [H | [(y & H) | (r & y & H & _)]]].
    - contradiction.
    - contradiction.
    - exact (Hc2 y H).
    - exact (Hc1 r y H).
  Qed.

  (** A binding of [x] to a typed value, with the copies [x.y] of the
      variables [X'] in the state [σ1] after it; [X'] is empty but for
      a call. *)
  Lemma inv_step : forall B Γ μ ρ σ σ1 E x v T X',
    inv B Γ μ ρ σ E -> fresh_ok m Δ Γ x = true -> has_ty v T = true ->
    (forall y, In y X' -> classify (copy_name x y) = KCopy x y) ->
    admissible Δ σ1 -> agree_outside X' σ σ1 ->
    extends E ((x, v) :: copies x X' σ1 ++ E) /\
    inv B ((x, T) :: Γ) (cur_call μ x X') ((x, v) :: ρ) σ1 ((x, v) :: copies x X' σ1 ++ E).
  Proof.
    intros B Γ μ ρ σ σ1 E x v T X' Hinv Hx Hty Hcopy Hσ1 Hagr.
    pose proof (fresh_unbound _ _ _ _ _ _ x Hinv Hx) as HxE.
    destruct (fresh_ok_inv m Δ Γ x Hx) as (Hlx & HxΓ & HxΔ).
    destruct Hinv as [Hρ Hagree Hdom Hlet Hstate Hσ Hbase].
    set (C := copies x X' σ1).
    assert (HC : forall z, assoc z C <> None -> exists y, In y X' /\ z = copy_name x y /\ classify z = KCopy x y).
    { intros z Hz. destruct (assoc_copies_key x X' σ1 z Hz) as (y & Hy & ->).
      exists y. repeat split; auto. }
    assert (HCE : forall z, assoc z C <> None -> assoc z E = None).
    { intros z Hz. destruct (HC z Hz) as (y & Hy & -> & Hc).
      destruct (assoc (copy_name x y) E) as [w | ] eqn:Ez; [exfalso | reflexivity].
      assert (Hb : assoc (copy_name x y) E <> None) by congruence.
      destruct (Hdom _ Hb) as [H | [H | [(y' & H) | (r & y' & H & Hr)]]].
      - destruct (let_ok_class m _ (Hlet _ H)) as [Hc1 _]. exact (Hc1 x y Hc).
      - destruct (delta_plain Δ _ HΔ H) as (Hp & _). rewrite (classify_plain _ Hp) in Hc. discriminate Hc.
      - congruence.
      - rewrite Hc in H. injection H as <- <-. contradiction. }
    assert (HΓC : forall z, let_ok m z = true -> assoc z C = None).
    { intros z Hz. destruct (assoc z C) as [w | ] eqn:Ez; [exfalso | reflexivity].
      destruct (HC z) as (y & _ & _ & Hc); [congruence | ].
      destruct (let_ok_class m z Hz) as [Hc1 _]. exact (Hc1 x y Hc). }
    assert (Hext : extends E ((x, v) :: C ++ E)).
    { intros z w Hz. rewrite assoc_cons_neq by (intros ->; congruence).
      rewrite assoc_app. destruct (assoc z C) as [w' | ] eqn:Ez; [ | exact Hz].
      exfalso. rewrite (HCE z) in Hz by congruence. discriminate Hz. }
    split; [exact Hext | ]. constructor.
    - apply env_ok_cons; assumption.
    - intros z Hz. destruct (String.eqb_spec z x) as [-> | Hne].
      + now rewrite !assoc_cons_eq.
      + rewrite !assoc_cons_neq by exact Hne. rewrite assoc_cons_neq in Hz by exact Hne.
        rewrite assoc_app, (HΓC z (Hlet z Hz)). apply Hagree, Hz.
    - intros z Hz. destruct (String.eqb_spec z x) as [-> | Hne].
      + left. rewrite assoc_cons_eq. discriminate.
      + rewrite assoc_cons_neq in Hz by exact Hne. rewrite assoc_app in Hz.
        destruct (assoc z C) as [w | ] eqn:Ez.
        * destruct (HC z) as (y & _ & _ & Hc); [congruence | ].
          right. right. right. exists x, y. split; [exact Hc | rewrite assoc_cons_eq; discriminate].
        * destruct (Hdom z Hz) as [H | [H | [H | (r & y & H & Hr)]]].
          -- left. apply assoc_cons_weak, H.
          -- right. left. exact H.
          -- right. right. left. exact H.
          -- right. right. right. exists r, y. split; [exact H | apply assoc_cons_weak, Hr].
    - intros z Hz. destruct (String.eqb_spec z x) as [-> | Hne]; [exact Hlx | ].
      rewrite assoc_cons_neq in Hz by exact Hne. exact (Hlet z Hz).
    - intros y U Hy. destruct (in_dec string_dec y X') as [Hin | Hout].
      + rewrite (cur_get_call_in μ x X' y Hin). cbn [eval_atom].
        rewrite assoc_cons_neq.
        * rewrite assoc_app. unfold C. rewrite (assoc_copies x X' σ1 y Hin).
          destruct (Hσ1 y U (assoc_some_In _ _ _ Hy)) as (w & Hw & _). rewrite Hw. reflexivity.
        * intros Ec. pose proof (Hcopy y Hin) as Hc. rewrite Ec in Hc.
          destruct (let_ok_class m x Hlx) as [Hc1 _]. exact (Hc1 x y Hc).
      + rewrite (cur_get_call_out μ x X' y Hout), (Hagr y Hout).
        destruct (Hσ y U (assoc_some_In _ _ _ Hy)) as (w & Hw & _). rewrite Hw.
        apply (eval_atom_ext E _ _ w Hext). rewrite (Hstate y U Hy). exact Hw.
    - exact Hσ1.
    - exact (extends_trans _ _ _ Hbase Hext).
  Qed.

  Lemma inv_bind : forall B Γ μ ρ σ E x v T,
    inv B Γ μ ρ σ E -> fresh_ok m Δ Γ x = true -> has_ty v T = true ->
    extends E ((x, v) :: E) /\ inv B ((x, T) :: Γ) μ ((x, v) :: ρ) σ ((x, v) :: E).
  Proof.
    intros B Γ μ ρ σ E x v T Hinv Hx Hty.
    exact (inv_step B Γ μ ρ σ σ E x v T [] Hinv Hx Hty (fun y Hy => match Hy with end)
             (inv_adm _ _ _ _ _ _ Hinv) (agree_refl [] σ)).
  Qed.

  (** The names of the entry stay bound to their values. *)
  Lemma base_delta_in : forall G Ξ B E, base_ok G Ξ B -> extends B E ->
    forall y U, assoc y Δ = Some U -> exists w, assoc y E = Some w /\ has_ty w U = true.
  Proof.
    intros G Ξ B E HB Hext y U Hy. destruct (base_delta _ _ _ HB y U Hy) as (w & Hw & Ht).
    exists w. split; [exact (Hext y w Hw) | exact Ht].
  Qed.

  Lemma base_ghost_in : forall G Ξ B E, base_ok G Ξ B -> extends B E ->
    forall g U, assoc g G = Some U -> exists w, assoc g E = Some w /\ has_ty w U = true.
  Proof.
    intros G Ξ B E HB Hext g U Hg. destruct (base_ghost _ _ _ HB g U Hg) as (w & Hw & Ht).
    exists w. split; [exact (Hext g w Hw) | exact Ht].
  Qed.

  (** ** The induction on fuel *)

  Lemma expr_ok_step : forall k, fun_ok k -> expr_ok k -> expr_ok (S k).
  Proof.
    intros k Hf IH scope inproc G Ξ B X Γ μ φ e ψ T ρ σ E HB He Hψ Hinv Hφ Hv.
    pose proof Hinv as [Hρ Hagree Hdom Hlet Hstate Hσ Hbase].
    destruct e as [a | x p args e' | x f args gs e' | x y e' | y a e' | c e1 e2];
      cbn [evalFuel]; cbn [ty_expr] in He; cbn [gen] in Hv.
    - (* return a *)
      destruct (atom_ty Γ a) as [T' | ] eqn:Ea; [ | discriminate He]. injection He as <-.
      destruct (eval_atom_typed ρ Γ a T' Hρ Ea) as (v & Ev & Hty). rewrite Ev.
      split; [intros _; apply agree_refl | ].
      intros F (Fnu & Fst & Fold & Fxi).
      assert (EvE : eval_atom E a = Some v) by (rewrite (atom_agree Γ ρ E a T' Hagree Ea); exact Ev).
      assert (Hg : hold E (ret_goal Δ μ (atom_type Γ a) a ψ)).
      { apply (emit_hold (LResult scope) φ _ E Hv). apply Hφ, extends_refl. }
      unfold atom_type in Hg. rewrite Ea in Hg.
      refine (proj1 (post_hold Δ Ξ [] T' a (cur_get μ) (fun y => AVar y) E F ψ v HΔ _ Hψ EvE Hty Fnu _ _ _) Hg).
      + intros z Hz. exact (proj1 (base_xi _ _ _ HB z Hz)).
      + intros y U Hy. right. split; [reflexivity | ].
        pose proof (in_map fst _ _ Hy) as Hz. cbn [fst] in Hz.
        destruct (base_xi _ _ _ HB y Hz) as (_ & Hb).
        rewrite (Fxi y Hz). symmetry. apply (extends_assoc B E y Hbase), Hb.
      + intros y U Hy. destruct (Hσ y U (assoc_some_In _ _ _ Hy)) as (w & Hw & Hwt).
        exists w. split; [rewrite (Hstate y U Hy); exact Hw | ].
        split; [exact Hwt | rewrite (Fst y U Hy); exact Hw].
      + intros y U Hy. destruct (base_delta_in G Ξ B E HB Hbase y U Hy) as (w & Hw & Hwt).
        exists w. split; [exact Hw | ]. split; [exact Hwt | ].
        rewrite (Fold y U Hy). destruct (base_delta _ _ _ HB y U Hy) as (w' & Hw' & _).
        rewrite <- (extends_assoc B E y Hbase) by congruence. exact Hw.
    - (* let x = p(args) in e' *)
      bind_in He u1 H1. bind_in He u2 H2.
      apply require_ok, args_ok_atoms_ty in H1. apply require_ok in H2.
      destruct (eval_atoms_typed ρ Γ args _ Hρ H1) as (vs & Evs & Hvs). rewrite Evs.
      assert (EvsE : eval_atoms E args = Some vs) by (rewrite (atoms_agree Γ ρ E args _ Hagree H1); exact Evs).
      destruct (prim_facts p) as (_ & _ & Hsig & _).
      assert (Hvt : vals_typed (prim_params p) vs) by (apply vals_typed_of_tys; rewrite Hsig; exact Hvs).
      destruct (bind_params_typed _ _ Hvt) as (ρp & Eρp & _).
      pose proof (bind_params_vals _ _ _ Eρp) as Eq. subst ρp.
      assert (Hpre : hold E (pre_inst (prim_contract p) (prim_params p) args)).
      { apply (emit_hold (LPre scope (prim_name p) x) φ _ E).
        - intros ob Hob. apply Hv, in_or_app. left. exact Hob.
        - apply Hφ, extends_refl. }
      destruct (prim_spec_sound p vs _ Hvs Eρp (prim_pre_hold p E args vs EvsE Hvt Hpre))
        as (v & Ev & Hty & Hpost).
      rewrite Ev.
      destruct (inv_bind B Γ μ ρ σ E x v _ Hinv H2 Hty) as (Hext & Hinv').
      apply (expr_ans_step Ξ B X _ e' ψ σ σ).
      { intros Hw. split; [exact Hw | apply agree_refl]. }
      apply (IH scope inproc G Ξ B X _ μ
               (extend φ (post_inst (prim_contract p) (prim_params p) (snd (prim_sig p)) args x))
               e' ψ T _ σ _ HB He Hψ Hinv').
      + intros E'' Hext'. pose proof (extends_trans _ _ _ Hext Hext') as Hext2.
        apply extend_Forall; [apply Hφ, Hext2 | intros _].
        apply (prim_post_hold p E'' args vs x v (eval_atoms_ext E E'' args vs Hext2 EvsE) Hvt).
        * apply Hext', assoc_cons_eq.
        * exact Hty.
        * exact Hpost.
      + intros ob Hob. apply Hv, in_or_app. right. exact Hob.
    - (* let x = f(args; gs) in e' *)
      destruct (find_fun f P) as [fd | ] eqn:Ef; [ | discriminate He].
      bind_in He u1 H1. bind_in He u2 H2. bind_in He u3 H3. bind_in He u4 H4.
      apply require_ok, args_ok_atoms_ty in H1. apply require_ok in H2, H3, H4.
      pose proof (find_fun_in _ _ _ Ef) as Hin. pose proof (find_fun_name _ _ _ Ef) as Hname. subst f.
      destruct (fun_facts fd Hin) as (Hps & HG' & Hbody & Hcok & _ & _).
      unfold ghosts_of in H2.
      set (c := hcontract_of Sp (fd_name fd)) in *.
      destruct (hcontract_ok_parts _ _ _ _ Hcok) as (Hpre_sc & Hpost_sc & Hmod).
      destruct (fresh_ok_inv m Δ Γ x H3) as (Hlx & HxΓ & HxΔ).
      destruct (eval_atoms_typed ρ Γ args _ Hρ H1) as (vs & Evs & Hvs). rewrite Evs.
      assert (EvsE : eval_atoms E args = Some vs) by (rewrite (atoms_agree Γ ρ E args _ Hagree H1); exact Evs).
      pose proof (vals_typed_of_tys _ _ Hvs) as Hvt.
      destruct (bind_params_typed _ _ Hvt) as (ρf & Eρf & Hρf). rewrite Eρf.
      destruct (ghost_args_eval Δ inproc G E (base_delta_in G Ξ B E HB Hbase) (base_ghost_in G Ξ B E HB Hbase)
                  gs (hc_ghost c) H2) as (gvs & Egs & Hgvt).
      (* the precondition of the callee *)
      assert (Hpre : pre_holds c (fd_params fd) vs gvs σ).
      { assert (Hg : hold E (call_pre Δ μ c (fd_params fd) args gs)).
        { apply (emit_hold (LPre scope (fd_name fd) x) φ _ E).
          - intros ob Hob. apply Hv, in_or_app. left. exact Hob.
          - apply Hφ, extends_refl. }
        unfold call_pre, hold in Hg. apply holds_fconj in Hg. rewrite Forall_map in Hg.
        unfold pre_holds. rewrite Forall_forall in Hg, Hpre_sc |- *. intros q Hq.
        specialize (Hg q Hq). rewrite call_args_all in Hg.
        refine (proj1 (pre_hold Δ (fd_params fd ++ hc_ghost c)
                         (zipb (hc_ghost c) (map ghost_atom gs) ++ zipb (fd_params fd) args)
                         (cur_get μ) E (pre_env (fd_params fd) vs (hc_ghost c) gvs σ) q HΔ _ _ _ _) Hg).
        - intros z Hz. exact (proj1 (proj2 (params_ghosts_xi Δ _ _ HΔ Hps HG' z Hz))).
        - rewrite <- app_assoc. exact (Hpre_sc q Hq).
        - apply (call_args_view Δ _ _ args gs vs gvs E _ HΔ Hps HG' EvsE Hvt Egs Hgvt).
          intros y w _ Hy. apply pre_env_args, Hy.
        - intros y U Hy. destruct (Hσ y U (assoc_some_In _ _ _ Hy)) as (w & Hw & Hwt).
          destruct (delta_outside Δ (fd_params fd) (hc_ghost c) y HΔ Hps HG') as (D1 & D2 & _); [congruence | ].
          exists w. split; [rewrite (Hstate y U Hy); exact Hw | ].
          split; [exact Hwt | rewrite (pre_env_state _ _ _ _ _ y D1 D2); exact Hw]. }
      (* the run of the callee *)
      pose proof (Hf fd vs gvs σ ρf Hin Hvt Hgvt Eρf Hσ Hpre) as Hcallee.
      pose proof (eval_typed k m P Sp Δ true _ ρf (fd_params fd) σ (fd_body fd) (fd_ret fd) HP Hρf Hσ Hbody)
        as Htyped.
      destruct (evalFuel k P σ ρf (fd_body fd)) as [v σ1 | | why]; [ | exact I | exact Hcallee].
      destruct Hcallee as [Hpost Hagr]. destruct Htyped as [Hty Hσ1].
      fold c in Hpost, Hagr.
      assert (Hcopy : forall y, In y (hc_mod c) -> classify (copy_name x y) = KCopy x y).
      { intros y Hy. destruct (delta_plain Δ y HΔ (Hmod y Hy)) as (_ & Hn & _). exact (classify_copy x y H4 Hn). }
      destruct (inv_step B Γ μ ρ σ σ1 E x v (fd_ret fd) (hc_mod c) Hinv H3 Hty Hcopy Hσ1 Hagr) as (Hext & Hinv').
      apply (expr_ans_step Ξ B X _ e' ψ σ σ1).
      { intros Hw. cbn [writes_within] in Hw. apply andb_prop in Hw as [Hsub Hw]. split; [exact Hw | ].
        intros y Hy. apply Hagr. intros Hy'. apply Hy. exact (proj1 (subset_In _ _) Hsub y Hy'). }
      apply (IH scope inproc G Ξ B X _ _
               (extend φ (call_post Δ μ (cur_call μ x (hc_mod c)) c (fd_params fd) (fd_ret fd) args gs x))
               e' ψ T _ σ1 _ HB He Hψ Hinv').
      + intros E'' Hext'. pose proof (extends_trans _ _ _ Hext Hext') as Hext2.
        apply extend_Forall; [apply Hφ, Hext2 | intros _].
        unfold call_post, res_subst. rewrite call_args_all.
        refine (proj2 (post_hold Δ (fd_params fd ++ hc_ghost c)
                         (zipb (hc_ghost c) (map ghost_atom gs) ++ zipb (fd_params fd) args)
                         (fd_ret fd) (AVar x) (cur_get (cur_call μ x (hc_mod c))) (cur_get μ) E''
                         (post_env (fd_params fd) vs (hc_ghost c) gvs v σ σ1) (hc_post c) v
                         HΔ _ _ _ Hty _ _ _ _) Hpost).
        * intros z Hz. exact (params_ghosts_xi Δ _ _ HΔ Hps HG' z Hz).
        * rewrite <- app_assoc. exact Hpost_sc.
        * cbn [eval_atom]. apply Hext', assoc_cons_eq.
        * apply assoc_cons_eq.
        * apply (call_args_view Δ _ _ args gs vs gvs E'' _ HΔ Hps HG'
                   (eval_atoms_ext E E'' args vs Hext2 EvsE) Hvt
                   (eval_atoms_ext E E'' _ gvs Hext2 Egs) Hgvt).
          intros y w Hn Hy. apply post_env_args; assumption.
        * intros y U Hy. destruct (Hσ1 y U (assoc_some_In _ _ _ Hy)) as (w & Hw & Hwt).
          destruct (delta_outside Δ (fd_params fd) (hc_ghost c) y HΔ Hps HG') as (D1 & D2 & _); [congruence | ].
          destruct (delta_plain Δ y HΔ) as (Dp & _ & Dn); [congruence | ].
          exists w. split.
          -- apply (eval_atom_ext _ E'' _ w Hext'). rewrite (inv_state _ _ _ _ _ _ Hinv' y U Hy). exact Hw.
          -- split; [exact Hwt | rewrite (post_env_state _ _ _ _ _ _ _ y Dn D1 D2 Dp); exact Hw].
        * intros y U Hy. destruct (Hσ y U (assoc_some_In _ _ _ Hy)) as (w & Hw & Hwt).
          destruct (delta_outside Δ (fd_params fd) (hc_ghost c) y HΔ Hps HG') as (_ & _ & D3 & D4); [congruence | ].
          exists w. split.
          -- apply (eval_atom_ext E E'' _ w Hext2). rewrite (Hstate y U Hy). exact Hw.
          -- split; [exact Hwt | exact (post_env_old _ _ _ _ _ _ _ y w D3 D4 Hw)].
      + intros ob Hob. apply Hv, in_or_app. right. exact Hob.
    - (* let x = read y in e' *)
      destruct (assoc y Δ) as [Ty | ] eqn:Ey; [ | discriminate He].
      bind_in He u1 H1. apply require_ok in H1.
      destruct (sread_admissible Δ σ y Ty Hσ (assoc_some_In _ _ _ Ey)) as (v & Er & Hty).
      assert (Eσ : assoc y σ = Some v).
      { unfold sread in Er. destruct (assoc y σ); [injection Er as ->; reflexivity | discriminate Er]. }
      rewrite Er.
      destruct (inv_bind B Γ μ ρ σ E x v Ty Hinv H1 Hty) as (Hext & Hinv').
      apply (expr_ans_step Ξ B X _ e' ψ σ σ).
      { intros Hw. split; [exact Hw | apply agree_refl]. }
      unfold state_type in Hv. rewrite Ey in Hv.
      apply (IH scope inproc G Ξ B X _ μ (extend φ (read_hyp Ty x (cur_get μ y))) e' ψ T _ σ _ HB He Hψ Hinv');
        [ | exact Hv].
      intros E'' Hext'. pose proof (extends_trans _ _ _ Hext Hext') as Hext2.
      apply extend_Forall; [apply Hφ, Hext2 | intros _].
      apply (read_hyp_hold E'' Ty x (cur_get μ y) v).
      + apply (eval_atom_ext E E'' _ v Hext2). rewrite (Hstate y Ty Ey). exact Eσ.
      + apply Hext', assoc_cons_eq.
    - (* write y a; e' *)
      destruct (assoc y Δ) as [Ty | ] eqn:Ey; [ | discriminate He].
      bind_in He u1 H1. apply require_ok, args_ok_atoms_ty in H1. cbn in H1.
      destruct (atom_ty Γ a) as [Ta | ] eqn:Ea; [ | discriminate H1]. injection H1 as ->.
      destruct (eval_atom_typed ρ Γ a Ty Hρ Ea) as (v & Ev & Hty). rewrite Ev.
      destruct (swrite_typed Δ σ y Ty v (delta_ok_nodup Δ HΔ) Hσ Ey Hty) as (σ1 & Ew & Hσ1).
      assert (Eu : assoc_update y v σ = Some σ1).
      { unfold swrite in Ew. destruct (assoc_update y v σ); [injection Ew as ->; reflexivity | discriminate Ew]. }
      rewrite Ew.
      apply (expr_ans_step Ξ B X _ e' ψ σ σ1).
      { intros Hw. cbn [writes_within] in Hw. apply andb_prop in Hw as [Hy Hw]. split; [exact Hw | ].
        intros z Hz. apply (assoc_update_neq y v σ σ1 z Eu). intros ->. apply Hz.
        exact (proj1 (subset_In [y] X) Hy y (or_introl eq_refl)). }
      apply (IH scope inproc G Ξ B X Γ (cur_set μ y a) φ e' ψ T ρ σ1 E HB He Hψ); [ | exact Hφ | exact Hv].
      constructor; try assumption.
      intros z U Hz. destruct (String.eqb_spec z y) as [-> | Hne].
      + rewrite cur_get_set_eq, (assoc_update_eq y v σ σ1 Eu), (atom_agree Γ ρ E a Ty Hagree Ea). exact Ev.
      + rewrite (cur_get_set_neq μ y a z Hne), (assoc_update_neq y v σ σ1 z Eu Hne). exact (Hstate z U Hz).
    - (* if c then e1 else e2 *)
      bind_in He u1 H1. bind_in He T1 HT1. bind_in He T2 HT2. bind_in He u2 H2. injection He as <-.
      apply require_ok in H1. apply require_ok, ty_eqb_eq in H2. subst T2.
      destruct (eval_cond_typed ρ Γ c Hρ H1) as (b & Eb). rewrite Eb.
      assert (EbE : eval_cond E c = Some b) by (rewrite (cond_agree Γ ρ E c Hagree H1); exact Eb).
      destruct b.
      + apply (expr_ans_step Ξ B X _ e1 ψ σ σ).
        { intros Hw. cbn [writes_within] in Hw. apply andb_prop in Hw as [Hw _].
          split; [exact Hw | apply agree_refl]. }
        apply (IH scope inproc G Ξ B X Γ μ (extend φ (cond_formula c)) e1 ψ T1 ρ σ E HB HT1 Hψ Hinv).
        * intros E' Hext. apply extend_Forall; [apply Hφ, Hext | intros _].
          apply (cond_holds_iff E' c true (eval_cond_ext E E' c true Hext EbE)). reflexivity.
        * intros ob Hob. apply Hv, in_or_app. left. exact Hob.
      + apply (expr_ans_step Ξ B X _ e2 ψ σ σ).
        { intros Hw. cbn [writes_within] in Hw. apply andb_prop in Hw as [_ Hw].
          split; [exact Hw | apply agree_refl]. }
        apply (IH scope inproc G Ξ B X Γ μ (extend φ (FNot (cond_formula c))) e2 ψ T1 ρ σ E HB HT2 Hψ Hinv).
        * intros E' Hext. apply extend_Forall; [apply Hφ, Hext | intros _].
          intros Hc. apply (cond_holds_iff E' c false (eval_cond_ext E E' c false Hext EbE)) in Hc.
          discriminate Hc.
        * intros ob Hob. apply Hv, in_or_app. right. exact Hob.
  Qed.

  (** A body under its contract: the environment of the entry binds
      the parameters, the ghost parameters and the state. *)
  Lemma fun_ok_of_expr : forall k, expr_ok k -> fun_ok k.
  Proof.
    intros k IH fd vs gvs σ ρf Hin Hvt Hgvt Eρf Hσ Hpre.
    destruct (fun_facts fd Hin) as (Hps & HG & Hbody & Hcok & Hww & Hobs).
    set (c := hcontract_of Sp (fd_name fd)) in *.
    destruct (hcontract_ok_parts _ _ _ _ Hcok) as (Hpre_sc & Hpost_sc & Hmod).
    destruct (bind_params_typed _ _ Hvt) as (ρ' & Eρ' & Hρf). rewrite Eρf in Eρ'. injection Eρ' as <-.
    pose proof (bind_params_vals _ _ _ Eρf) as Eq. subst ρf.
    set (ps := fd_params fd) in *. set (G := hc_ghost c) in *.
    set (B := bind_vals ps vs ++ bind_vals G gvs ++ state_env Δ σ).
    assert (HBarg : forall z w, assoc z (bind_vals ps vs ++ bind_vals G gvs) = Some w -> assoc z B = Some w).
    { intros z w H. unfold B. rewrite app_assoc. apply assoc_app_some, H. }
    assert (HBΔ : forall y, assoc y Δ <> None -> assoc y B = assoc y σ).
    { intros y Hy. destruct (delta_outside Δ ps G y HΔ Hps HG Hy) as (D1 & D2 & _).
      unfold B. rewrite !assoc_app, (assoc_bind_vals_none ps vs y D1), (assoc_bind_vals_none G gvs y D2).
      apply assoc_state_env_in, Hy. }
    assert (HBase : base_ok G (ps ++ G) B).
    { constructor.
      - intros y U Hy. destruct (Hσ y U (assoc_some_In _ _ _ Hy)) as (w & Hw & Ht).
        exists w. split; [rewrite HBΔ by congruence; exact Hw | exact Ht].
      - intros g U Hg. destruct (assoc_bind_vals G gvs g U Hgvt Hg) as (w & Hw & Ht).
        exists w. split; [ | exact Ht]. apply HBarg. rewrite assoc_app.
        destruct (ghost_xi Δ G g U HΔ HG Hg) as (_ & Hnp).
        destruct (assoc g ps) as [T' | ] eqn:Egp.
        + destruct (param_xi Δ ps g T' Hps Egp) as (_ & Hp). congruence.
        + rewrite (assoc_bind_vals_none ps vs g Egp). exact Hw.
      - intros z Hz. split; [exact (params_ghosts_xi Δ ps G HΔ Hps HG z Hz) | ].
        destruct (args_bound ps vs G gvs z Hvt Hgvt Hz) as (w & Hw). rewrite (HBarg z w Hw). discriminate. }
    assert (Hinv : inv B ps [] (bind_vals ps vs) σ B).
    { constructor.
      - exact Hρf.
      - intros z Hz. destruct (assoc z ps) as [U | ] eqn:Ez; [ | contradiction].
        destruct (assoc_bind_vals ps vs z U Hvt Ez) as (w & Hw & _).
        rewrite Hw. apply HBarg, assoc_app_some, Hw.
      - intros z Hz. unfold B in Hz. rewrite !assoc_app in Hz.
        destruct (assoc z (bind_vals ps vs)) as [w | ] eqn:E1.
        + left. apply (bind_vals_key ps vs z). congruence.
        + destruct (assoc z (bind_vals G gvs)) as [w | ] eqn:E2.
          * right. right. left.
            assert (Hg : assoc z G <> None) by (apply (bind_vals_key G gvs z); congruence).
            destruct (assoc z G) as [U | ] eqn:Ez; [ | contradiction].
            destruct (ghosts_ok_parts Δ G HG) as (_ & Hgh). destruct (Hgh z U Ez) as (y & Hc & _). eauto.
          * right. left. exact (state_env_key Δ σ z Hz).
      - intros z Hz. destruct (assoc z ps) as [U | ] eqn:Ez; [ | contradiction].
        destruct (params_ok_parts Δ ps Hps) as (_ & Hpp). destruct (Hpp z U Ez) as (Hvar & _).
        exact (var_ok_let m z Hvar).
      - intros y U Hy. cbn. apply HBΔ. congruence.
      - exact Hσ.
      - apply extends_refl. }
    assert (Hbound : forall y, In y (map fst (ps ++ G ++ Δ)) -> assoc y B <> None).
    { intros y Hy. rewrite app_assoc, map_app in Hy. apply in_app_or in Hy as [Hy | Hy].
      - destruct (args_bound ps vs G gvs y Hvt Hgvt Hy) as (w & Hw). rewrite (HBarg y w Hw). discriminate.
      - destruct (assoc_In_some _ _ Hy) as (U & Ey).
        destruct (Hσ y U (assoc_some_In _ _ _ Ey)) as (w & Hw & _). rewrite HBΔ by congruence. congruence. }
    assert (Hhyps : holds_in B (pre_hyps c)).
    { intros E' Hext. unfold pre_hyps. apply fold_extend_Forall; [constructor | ].
      unfold pre_holds in Hpre. fold G ps in Hpre. rewrite Forall_forall in Hpre, Hpre_sc |- *. intros q Hq.
      apply (hold_ext _ B E' q (Hpre_sc q Hq) Hbound Hext).
      refine (proj1 (holds_assoc_agree _ _ q _) (Hpre q Hq)).
      intros y Hy. pose proof (scoped_names _ q (Hpre_sc q Hq) y Hy) as Hyc.
      unfold pre_env, B. rewrite !assoc_app.
      destruct (assoc y (bind_vals ps vs)) as [w | ] eqn:E1; [reflexivity | ].
      destruct (assoc y (bind_vals G gvs)) as [w | ] eqn:E2; [reflexivity | ].
      symmetry. apply assoc_state_env_in.
      rewrite app_assoc, map_app in Hyc. apply in_app_or in Hyc as [Hyc | Hyc].
      - destruct (args_bound ps vs G gvs y Hvt Hgvt Hyc) as (w & Hw). rewrite assoc_app, E1, E2 in Hw. discriminate Hw.
      - destruct (assoc_In_some _ _ Hyc) as (U & Ey). congruence. }
    assert (Hψ : scoped ((nu, fd_ret fd) :: (ps ++ G) ++ Δ ++ old_ctx Δ) (hc_post c)).
    { rewrite <- app_assoc. exact Hpost_sc. }
    pose proof (IH (fd_name fd) true G (ps ++ G) B (hc_mod c) ps [] (pre_hyps c) (fd_body fd) (hc_post c)
                  (fd_ret fd) (bind_vals ps vs) σ B HBase Hbody Hψ Hinv Hhyps Hobs) as Hans.
    destruct (evalFuel k P σ (bind_vals ps vs) (fd_body fd)) as [v σ' | | why]; [ | exact I | exact Hans].
    destruct Hans as [Hag Hret]. split; [ | exact (Hag Hww)].
    unfold post_holds. apply Hret. split; [apply assoc_cons_eq | ]. split; [ | split].
    - intros y U Hy. destruct (delta_outside Δ ps G y HΔ Hps HG) as (D1 & D2 & _); [congruence | ].
      destruct (delta_plain Δ y HΔ) as (Dp & _ & Dn); [congruence | ].
      exact (post_env_state _ _ _ _ _ _ _ y Dn D1 D2 Dp).
    - intros y U Hy. destruct (delta_outside Δ ps G y HΔ Hps HG) as (_ & _ & D3 & D4); [congruence | ].
      destruct (Hσ y U (assoc_some_In _ _ _ Hy)) as (w & Hw & _).
      rewrite HBΔ by congruence. rewrite Hw. exact (post_env_old _ _ _ _ _ _ _ y w D3 D4 Hw).
    - intros z Hz. destruct (args_bound ps vs G gvs z Hvt Hgvt Hz) as (w & Hw).
      destruct (params_ghosts_xi Δ ps G HΔ Hps HG z Hz) as (Hn & _).
      rewrite (HBarg z w Hw). exact (post_env_args _ _ _ _ _ _ _ z w Hn Hw).
  Qed.

  Theorem guarantee : forall k, fun_ok k /\ expr_ok k.
  Proof.
    induction k as [|k [IHf IHe]].
    - split.
      + intros fd vs gvs σ ρf _ _ _ _ _ _. exact I.
      + intros scope inproc G Ξ B X Γ μ φ e ψ T ρ σ E _ _ _ _ _ _. exact I.
    - pose proof (expr_ok_step k IHf IHe) as He. split; [exact (fun_ok_of_expr (S k) He) | exact He].
  Qed.

  (** ** The guarantee *)

  Theorem fun_sound : forall fd vs gvs σ k, In fd P ->
    vals_typed (fd_params fd) vs -> vals_typed (hc_ghost (hcontract_of Sp (fd_name fd))) gvs ->
    admissible Δ σ -> pre_holds (hcontract_of Sp (fd_name fd)) (fd_params fd) vs gvs σ ->
    find_fun (fd_name fd) P = Some fd /\
    exists ρ, bind_params (fd_params fd) vs = Some ρ /\
      match evalFuel k P σ ρ (fd_body fd) with
      | Value v σ' =>
          admissible Δ σ' /\ post_holds (hcontract_of Sp (fd_name fd)) (fd_params fd) vs gvs v σ σ' /\
          agree_outside (hc_mod (hcontract_of Sp (fd_name fd))) σ σ'
      | Timeout => True
      | Stuck _ => False
      end.
  Proof.
    intros fd vs gvs σ k Hin Hvt Hgvt Hσ Hpre.
    destruct (body_typed m Δ Sp P fd vs σ k HP Hin Hvt Hσ) as (Hfind & ρ & Eρ & Htyped).
    split; [exact Hfind | ]. exists ρ. split; [exact Eρ | ].
    pose proof (proj1 (guarantee k) fd vs gvs σ ρ Hin Hvt Hgvt Eρ Hσ Hpre) as H.
    destruct (evalFuel k P σ ρ (fd_body fd)) as [v σ' | | why]; [ | exact I | exact H].
    destruct H as [H1 H2]. destruct Htyped as [_ Hσ']. auto.
  Qed.

  Theorem client_sound : forall cl T σ k,
    ty_client m Δ Sp P cl = Ok T -> all_valid (client_obligations Δ Sp P cl) ->
    admissible Δ σ -> Forall (hold σ) (cl_pre cl) ->
    match evalFuel k P σ [] (cl_body cl) with
    | Value _ σ' => admissible Δ σ' /\ hold σ' (cl_post cl)
    | Timeout => True
    | Stuck _ => False
    end.
  Proof.
    intros cl T σ k Hty Hobs Hσ Hpre.
    unfold ty_client in Hty. bind_in Hty u1 H1. apply require_ok in H1.
    unfold client_scoped in H1. apply andb_prop in H1 as [Hpre_sc Hpost_sc].
    rewrite forallb_forall in Hpre_sc.
    set (B := state_env Δ σ).
    assert (HBΔ : forall y, assoc y Δ <> None -> assoc y B = assoc y σ).
    { intros y Hy. apply assoc_state_env_in, Hy. }
    assert (HBase : base_ok [] [] B).
    { constructor.
      - intros y U Hy. destruct (Hσ y U (assoc_some_In _ _ _ Hy)) as (w & Hw & Ht).
        exists w. split; [rewrite HBΔ by congruence; exact Hw | exact Ht].
      - intros g U Hg. discriminate Hg.
      - intros z []. }
    assert (Hρ : env_ok [] []) by (intros x U Hx; discriminate Hx).
    assert (Hinv : inv B [] [] [] σ B).
    { constructor.
      - exact Hρ.
      - intros z Hz. contradiction.
      - intros z Hz. right. left. exact (state_env_key Δ σ z Hz).
      - intros z Hz. contradiction.
      - intros y U Hy. cbn. apply HBΔ. congruence.
      - exact Hσ.
      - apply extends_refl. }
    assert (Hbound : forall y, In y (map fst Δ) -> assoc y B <> None).
    { intros y Hy. destruct (assoc_In_some _ _ Hy) as (U & Ey).
      destruct (Hσ y U (assoc_some_In _ _ _ Ey)) as (w & Hw & _). rewrite HBΔ by congruence. congruence. }
    assert (Hhyps : holds_in B (fold_left extend (cl_pre cl) [])).
    { intros E' Hext. apply fold_extend_Forall; [constructor | ].
      rewrite Forall_forall in Hpre |- *. intros q Hq.
      apply (hold_ext Δ B E' q (Hpre_sc q Hq) Hbound Hext).
      refine (proj1 (holds_assoc_agree _ _ q _) (Hpre q Hq)).
      intros y Hy. pose proof (scoped_names Δ q (Hpre_sc q Hq) y Hy) as Hyc.
      destruct (assoc_In_some _ _ Hyc) as (U & Ey). symmetry. apply HBΔ. congruence. }
    assert (Hψ : scoped ((nu, T) :: [] ++ Δ ++ old_ctx Δ) (cl_post cl)).
    { apply (scoped_mono Δ); [ | exact Hpost_sc]. intros p Hp. right. apply in_or_app. right. apply in_or_app. left. exact Hp. }
    pose proof (proj2 (guarantee k) client_scope false [] [] B [] [] [] (fold_left extend (cl_pre cl) [])
                  (cl_body cl) (cl_post cl) T [] σ B HBase Hty Hψ Hinv Hhyps Hobs) as Hans.
    pose proof (eval_typed k m P Sp Δ false [] [] [] σ (cl_body cl) T HP Hρ Hσ Hty) as Htyped.
    destruct (evalFuel k P σ [] (cl_body cl)) as [v σ' | | why]; [ | exact I | exact Hans].
    destruct Hans as [_ Hret]. destruct Htyped as [_ Hσ']. split; [exact Hσ' | ].
    assert (HF : forall y, assoc y Δ <> None -> assoc y ((nu, v) :: old_env B ++ σ') = assoc y σ').
    { intros y Hy. destruct (delta_plain Δ y HΔ Hy) as (Dp & _ & Dn).
      rewrite assoc_cons_neq by exact Dn. rewrite assoc_app, (assoc_old_env_plain B y Dp). reflexivity. }
    refine (proj1 (holds_assoc_agree _ _ (cl_post cl) _) (Hret ((nu, v) :: old_env B ++ σ') _)).
    - intros y Hy. pose proof (scoped_names Δ _ Hpost_sc y Hy) as Hyc.
      destruct (assoc_In_some _ _ Hyc) as (U & Ey). apply HF. congruence.
    - split; [apply assoc_cons_eq | ]. split; [ | split].
      + intros y U Hy. apply HF. congruence.
      + intros y U Hy. rewrite assoc_cons_neq by apply old_not_nu.
        destruct (Hσ y U (assoc_some_In _ _ _ Hy)) as (w & Hw & _).
        rewrite HBΔ by congruence. rewrite Hw. apply assoc_app_some. rewrite assoc_old_env, HBΔ by congruence.
        exact Hw.
      + intros z [].
  Qed.
End Guarantee.
