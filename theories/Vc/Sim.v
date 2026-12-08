(** * The agreement of the two algorithms: the simulation

    The theorem behind [agree_obligations] of Contracts.v, for every
    command: the nested formula of algorithm 1, [wp c k], and the index
    of algorithm 2 on the translation, [windex (tr c n K)], hold in the
    same cases.  Both are formulas [wpf], and by [flatten_sem] of
    Logic/Wsem.v the validity of their obligations is their truth in
    every valuation with non-negative array lengths that satisfies the
    hypotheses; so the two formulas are compared, each over all such
    valuations of its side.  Not valuation by valuation: in one
    valuation the two may differ ([agree_not_pointwise] of
    Vc/AgreeAll.v).

    The relation [sim], the map [view], the invariant [Inv] and the
    general rules of [sim] are in Vc/SimRel.v.

    ** The steps

    [trTerm_sim] and [tr_sim] go by induction on the term and the
    command, in continuation-passing style as the translation: the
    hypothesis is the relation for the continuations at every smaller Θ.
    A step of algorithm 1 is an equality of valuations: [x := t] is
    [view (μ[x ↦ a]) ρ = (view μ ρ)[x ↦ u]] where the atom [a] and the
    term [u] have one value; a call is the same with the copies; [pop]
    changes one length.  A formula of the program — a contract, an
    invariant, the stable context R — is over the state and [old], and
    its instance by the chain of substitutions of [gen] under ρ is the
    formula itself under [view μ ρ] ([state_layer], [two_layer],
    [loop_layer] of Vc/SimRel.v).  No uniqueness of [rd.N] or [cl.N] is
    used: both formulas bind the same names in the same places.

    What the steps ask of the command is [wcmd_ok] of Vc/SimCond.v.
    Vc/Source.v derives it from [source_ok] and does not import this
    module; Vc/AgreeAll.v applies the simulation to the three kinds of
    triples and gathers the lists. *)

From Stdlib Require Import String List ZArith Lia.
Import ListNotations.
From Liquid.Common Require Import Assoc.
From Liquid.Logic Require Import Formula Subst Obligation.
From Liquid.Lang Require Import Typing(nu).
From Liquid.Refine Require Import Env(fnames, scoped).
From Liquid.Refine Require Import Spec(aterm, bind_atom, inst_subst, res_subst, pre_inst, post_inst,
  cond_formula).
From Liquid.Refine Require Import Wp(wpf(..)).
From Hoare.Logic Require Import Wpf Wsem.
From Hoare.Lang Require Import Names Syntax Typing.
From Hoare.HoareTy Require Import Spec Gen Index Env.
From Hoare.While Require Import Syntax Mod Known Translate.
From Hoare.Vc Require Import Term Wp SimCond SimRel.

Local Open Scope Z_scope.
Local Open Scope list_scope.

(** ** The contracts of the primitives on the atoms of the translation *)

Lemma prim_pre_add : forall ki ρ a1 a2,
  holds ki ρ (pre_inst (prim_contract PAdd) (prim_params PAdd) [a1; a2]).
Proof. intros. exact eq_refl. Qed.

Lemma prim_post_add : forall ki ρ a1 a2 r,
  holds ki ρ (post_inst (prim_contract PAdd) (prim_params PAdd) (snd (prim_sig PAdd)) [a1; a2] r)
  <-> vint ρ r = aint ρ a1 + aint ρ a2.
Proof. intros. reflexivity. Qed.

Lemma prim_pre_sub : forall ki ρ a1 a2,
  holds ki ρ (pre_inst (prim_contract PSub) (prim_params PSub) [a1; a2]).
Proof. intros. exact eq_refl. Qed.

Lemma prim_post_sub : forall ki ρ a1 a2 r,
  holds ki ρ (post_inst (prim_contract PSub) (prim_params PSub) (snd (prim_sig PSub)) [a1; a2] r)
  <-> vint ρ r = aint ρ a1 - aint ρ a2.
Proof. intros. reflexivity. Qed.

Lemma prim_pre_length : forall ki ρ a,
  holds ki ρ (pre_inst (prim_contract PLength) (prim_params PLength) [a]).
Proof. intros. exact eq_refl. Qed.

Lemma prim_post_length : forall ki ρ t r,
  holds ki ρ (post_inst (prim_contract PLength) (prim_params PLength) (snd (prim_sig PLength)) [AVar t] r)
  <-> vint ρ r = vlen ρ t /\ 0 <= vint ρ r.
Proof. intros. reflexivity. Qed.

Lemma prim_pre_get : forall ki ρ t ai,
  holds ki ρ (pre_inst (prim_contract PGet) (prim_params PGet) [AVar t; ai])
  <-> 0 <= aint ρ ai /\ aint ρ ai < vlen ρ t.
Proof. intros. reflexivity. Qed.

Lemma prim_post_get : forall ki ρ t ai r,
  holds ki ρ (post_inst (prim_contract PGet) (prim_params PGet) (snd (prim_sig PGet)) [AVar t; ai] r).
Proof. intros. exact eq_refl. Qed.

Lemma prim_pre_set : forall ki ρ t ai av,
  holds ki ρ (pre_inst (prim_contract PSet) (prim_params PSet) [AVar t; ai; av])
  <-> 0 <= aint ρ ai /\ aint ρ ai < vlen ρ t.
Proof. intros. reflexivity. Qed.

Lemma prim_post_set : forall ki ρ t ai av r,
  holds ki ρ (post_inst (prim_contract PSet) (prim_params PSet) (snd (prim_sig PSet)) [AVar t; ai; av] r)
  <-> vlen ρ r = vlen ρ t.
Proof. intros. reflexivity. Qed.

Lemma prim_pre_pop : forall ki ρ t,
  holds ki ρ (pre_inst (prim_contract PPop) (prim_params PPop) [AVar t]) <-> 0 < vlen ρ t.
Proof. intros. reflexivity. Qed.

Lemma prim_post_pop : forall ki ρ t r,
  holds ki ρ (post_inst (prim_contract PPop) (prim_params PPop) (snd (prim_sig PPop)) [AVar t] r)
  <-> vlen ρ r = vlen ρ t - 1.
Proof. intros. reflexivity. Qed.

(** ** Pure terms *)

Lemma wpTerm_pure : forall sc t k, pure t = true -> wpTerm sc t k = k (pterm t).
Proof.
  intros sc t. induction t as [x | z | t1 IH1 t2 IH2 | t1 IH1 t2 IH2 | a | r a i IH]; intros k H;
    cbn [wpTerm pterm]; try reflexivity; cbn [pure] in H; try discriminate H.
  - apply andb_prop in H as [H1 H2]. now rewrite IH1, IH2.
  - apply andb_prop in H as [H1 H2]. now rewrite IH1, IH2.
Qed.

Lemma Forall_iff : forall {A} (F G : A -> Prop) l,
  (forall x, In x l -> (F x <-> G x)) -> Forall F l <-> Forall G l.
Proof.
  intros A F G l H. rewrite !Forall_forall. split; intros K x Hx; apply (H x Hx), K, Hx.
Qed.

Lemma assoc_filter_fst : forall (g : string -> bool) (D : senv) y U,
  assoc y D = Some U -> g y = true -> assoc y (filter (fun p => g (fst p)) D) = Some U.
Proof.
  intros g D y U. induction D as [|[x T] D IH]; cbn [assoc filter fst]; intros H Hg; [discriminate H | ].
  destruct (String.eqb y x) eqn:E.
  - apply String.eqb_eq in E. subst x. rewrite Hg. cbn [assoc]. now rewrite String.eqb_refl.
  - destruct (g x); [cbn [assoc]; rewrite E | ]; exact (IH H Hg).
Qed.

Lemma uses_old_in : forall fs p y, In p fs -> In (old_name y) (fnames p) -> uses_old fs y = true.
Proof.
  intros fs p y Hp Hn. unfold uses_old. apply existsb_exists. exists p. split; [exact Hp | apply memb_In, Hn].
Qed.

Lemma holds_subst2 : forall ki σ s ρ p,
  holds ki ρ (fsubst σ (fsubst s p)) <-> holds ki (subst_val s (subst_val σ ρ)) p.
Proof. intros ki σ s ρ p. rewrite !holds_subst. reflexivity. Qed.

Lemma holds_fand_not : forall ki ρ p q, holds ki ρ (fand p (FNot q)) <-> holds ki ρ p /\ ~ holds ki ρ q.
Proof. intros ki ρ p q. rewrite holds_fand. reflexivity. Qed.

Lemma holds_post_split : forall ki σ s ρ p q,
  holds ki ρ (fsubst σ (fsubst s (fand p (FNot q)))) <->
  holds ki ρ (fsubst σ (fsubst s p)) /\ ~ holds ki ρ (fsubst σ (fsubst s q)).
Proof. intros ki σ s ρ p q. rewrite !holds_subst2. apply holds_fand_not. Qed.

Lemma holds_names : forall ki ρ1 ρ2 p,
  (forall x, In x (fnames p) -> vint ρ1 x = vint ρ2 x /\ vbool ρ1 x = vbool ρ2 x /\ vlen ρ1 x = vlen ρ2 x) ->
  holds ki ρ1 p <-> holds ki ρ2 p.
Proof.
  intros ki ρ1 ρ2 p H. apply holds_agree.
  assert (H' : forall x, In x (fvars p) \/ In x (fbvars p) \/ In x (flens p) ->
             vint ρ1 x = vint ρ2 x /\ vbool ρ1 x = vbool ρ2 x /\ vlen ρ1 x = vlen ρ2 x).
  { intros x Hx. apply H. unfold fnames. rewrite !in_app_iff. exact Hx. }
  split; [ | split]; intros x Hx;
    [ exact (proj1 (H' x (or_introl Hx)))
    | exact (proj1 (proj2 (H' x (or_intror (or_introl Hx)))))
    | exact (proj2 (proj2 (H' x (or_intror (or_intror Hx))))) ].
Qed.

(** ** The simulation *)

Section Sim.
  Variable ki : kinterp.
  (** The values of the names of algorithm 2 alone. *)
  Variable β : valuation.
  Variable Δ : senv.
  Hypothesis HΔ : delta_ok Δ = true.
  Variable m : vmode.

  Variable P : prog.
  Variable Sp : hspec.
  Variable procs : list wproc.
  Variable Rs : rtable.
  Variable scope : string.

  Local Notation wi := (windex P Sp Δ scope).

  (** The relation of Vc/SimRel.v over the variables of the section. *)
  Local Notation view := (view β Δ m).
  Local Notation view_int := (view_int β Δ m).
  Local Notation view_arr := (view_arr β Δ m).
  Local Notation view_old_int := (view_old_int β Δ HΔ m).
  Local Notation view_old_arr := (view_old_arr β Δ HΔ m).
  Local Notation view_rd := (view_rd β Δ HΔ m).
  Local Notation view_mu_int := (view_mu_int β Δ m).
  Local Notation view_mu_len := (view_mu_len β Δ m).
  Local Notation view_assign := (view_assign β Δ m).
  Local Notation view_assign_arr := (view_assign_arr β Δ m).
  Local Notation view_copies := (view_copies β Δ HΔ m).
  Local Notation view_pop := (view_pop β Δ m).
  Local Notation view_set := (view_set β Δ m).
  Local Notation call_post_view := (call_post_view ki β Δ HΔ m).
  Local Notation Inv := (Inv Δ).
  Local Notation inv_nonneg := (inv_nonneg Δ).
  Local Notation inv_low := (inv_low Δ).
  Local Notation inv_arr := (inv_arr Δ).
  Local Notation inv_view := (inv_view ki β Δ HΔ m).
  Local Notation vall := (vall ki).
  Local Notation aall := (aall ki β Δ m).
  Local Notation sim := (sim ki β Δ m).
  Local Notation sim_let_int := (sim_let_int ki β Δ HΔ m).
  Local Notation sim_let_len := (sim_let_len ki β Δ HΔ m).
  Local Notation sim_goal_true := (sim_goal_true ki β Δ m).
  Local Notation sim_goal_cond := (sim_goal_cond ki β Δ m).
  Local Notation sim_goal := (sim_goal ki β Δ m).
  Local Notation sim_leaf := (sim_leaf ki β Δ m).
  Local Notation sim_imp_true := (sim_imp_true ki β Δ m).
  Local Notation sim_subst := (sim_subst ki β Δ m).
  Local Notation sim_node := (sim_node ki β Δ m).
  Local Notation sim_veq := (sim_veq ki β Δ m).
  Local Notation sim_if := (sim_if ki β Δ m).
  Local Notation sim_call := (sim_call ki β Δ m).
  Local Notation sim_all_r := (sim_all_r ki β Δ m).
  Local Notation arrs := (arrs Δ).
  Local Notation arrs_nil := (arrs_nil Δ).
  Local Notation inv_set := (inv_set Δ).
  Local Notation inv_call := (inv_call Δ HΔ).
  Local Notation view_state := (view_state β Δ m).
  Local Notation state_view := (state_view ki β Δ HΔ m).

  (** The conditions of Vc/SimCond.v over the variables of the section. *)
  Local Notation wterm_ok := (wterm_ok Δ).
  Local Notation wcond_ok := (wcond_ok Δ).
  Local Notation fun_fact := (fun_fact P Sp).
  Local Notation proc_fact := (proc_fact Δ P Sp).
  Local Notation loop_fact := (loop_fact Δ m P Sp procs Rs).
  Local Notation cmd_ok := (cmd_ok Δ P Sp procs).
  Local Notation wcmd_ok := (wcmd_ok Δ m P Sp procs Rs).

  (** [let tmp.n = read y] for an integer [y]. *)
  Lemma sim_read_int : forall n μ Θ Γ y e ψ w1,
    Inv n μ Θ -> assoc y Δ = Some TyInt ->
    (forall Θ', Inv (S n) μ Θ' -> (forall ρ, Θ' ρ -> Θ ρ) ->
       (forall ρ, Θ' ρ -> vint ρ (tmp_name n) = vint (view μ ρ) y) ->
       sim Θ' μ (wi ((tmp_name n, TyInt) :: Γ) μ e ψ) w1) ->
    sim Θ μ (wi Γ μ (ERead (tmp_name n) y e) ψ) w1.
  Proof.
    intros n μ Θ Γ y e ψ w1 HI Hy Hk. cbn [windex]. unfold state_type. rewrite Hy. cbn [read_hyp].
    apply (sim_let_int n μ Θ _ (fun ρ => aint ρ (cur_get μ y))); [exact HI | | | ].
    - intros ρ _. reflexivity.
    - intros ρ ρ' E. exact (aint_below n _ ρ ρ' (inv_low n μ Θ HI y TyInt Hy) E).
    - intros HI'. apply Hk; [exact HI' | intros ρ [H _]; exact H | ].
      intros ρ [_ H]. rewrite H. symmetry. apply view_int, Hy.
  Qed.

  (** [let tmp.n = read a] for an array [a]. *)
  Lemma sim_read_arr : forall n μ Θ Γ a e ψ w1,
    Inv n μ Θ -> assoc a Δ = Some TyArr ->
    (forall Θ', Inv (S n) μ Θ' -> (forall ρ, Θ' ρ -> Θ ρ) ->
       (forall ρ, Θ' ρ -> vlen ρ (tmp_name n) = vlen (view μ ρ) a) ->
       sim Θ' μ (wi ((tmp_name n, TyArr) :: Γ) μ e ψ) w1) ->
    sim Θ μ (wi Γ μ (ERead (tmp_name n) a e) ψ) w1.
  Proof.
    intros n μ Θ Γ a e ψ w1 HI Ha Hk. destruct (inv_arr n μ Θ HI a Ha) as (w & Ew).
    pose proof (inv_low n μ Θ HI a TyArr Ha) as Lw. rewrite Ew in Lw. cbn [atom_low] in Lw.
    cbn [windex]. unfold state_type. rewrite Ha, Ew. cbn [read_hyp].
    apply (sim_let_len n μ Θ _ (fun ρ => vlen ρ w)); [exact HI | | | | ].
    - intros ρ _. reflexivity.
    - intros ρ ρ' E. exact (proj2 (proj2 E) w Lw).
    - intros ρ Hρ. exact (inv_nonneg n μ Θ HI ρ Hρ w).
    - intros HI'. apply Hk; [exact HI' | intros ρ [H _]; exact H | ].
      intros ρ [_ H]. rewrite H, (view_arr μ ρ a Ha), Ew. reflexivity.
  Qed.

  (** A primitive with an integer result [tmp.n], defined by [F]. *)
  Lemma sim_prim_int : forall n μ Θ Γ p args e ψ (F : valuation -> Z) w1,
    Inv n μ Θ ->
    (forall ρ, holds ki ρ (pre_inst (prim_contract p) (prim_params p) args)) ->
    (forall ρ, Θ ρ ->
       (holds ki ρ (post_inst (prim_contract p) (prim_params p) (snd (prim_sig p)) args (tmp_name n))
        <-> vint ρ (tmp_name n) = F ρ)) ->
    (forall ρ ρ', eq_below n ρ ρ' -> F ρ = F ρ') ->
    (forall Θ', Inv (S n) μ Θ' -> (forall ρ, Θ' ρ -> Θ ρ) ->
       (forall ρ, Θ' ρ -> vint ρ (tmp_name n) = F ρ) ->
       sim Θ' μ (wi ((tmp_name n, snd (prim_sig p)) :: Γ) μ e ψ) w1) ->
    sim Θ μ (wi Γ μ (EPrim (tmp_name n) p args e) ψ) w1.
  Proof.
    intros n μ Θ Γ p args e ψ F w1 HI Hpre Hpost HF Hk. cbn [windex].
    apply sim_goal_true; [exact Hpre | ].
    apply (sim_let_int n μ Θ _ F); [exact HI | exact Hpost | exact HF | ].
    intros HI'. apply Hk; [exact HI' | intros ρ [H _]; exact H | intros ρ [_ H]; exact H].
  Qed.

  (** *** Terms *)

  Lemma trTerm_sim : forall t, wterm_ok t ->
    forall n k2 k1 Γ μ Θ ψ, Inv n μ Θ ->
    (forall n' Γ' Θ' a, (n <= n')%nat -> Inv n' μ Θ' -> (forall ρ, Θ' ρ -> Θ ρ) -> atom_low n' a ->
       (forall ρ, Θ' ρ -> aint ρ a = teval (view μ ρ) (pterm t)) ->
       sim Θ' μ (wi Γ' μ (k2 a n') ψ) (k1 (pterm t))) ->
    sim Θ μ (wi Γ μ (trTerm t n k2) ψ) (wpTerm scope t k1).
  Proof.
    induction t as [x | z | t1 IH1 t2 IH2 | t1 IH1 t2 IH2 | a | r a i IH];
      intros Hok n k2 k1 Γ μ Θ ψ HI Hk; cbn [wterm_ok] in Hok; cbn [trTerm wpTerm pterm] in *.
    - apply (sim_read_int n μ Θ Γ x _ ψ _ HI Hok). intros Θ' HI' Hs Hv.
      apply (Hk (S n) _ Θ' (AVar (tmp_name n))); [lia | exact HI' | exact Hs | apply low_tmp; lia | exact Hv].
    - apply (Hk n Γ Θ (ANum z)); [lia | exact HI | auto | exact I | intros; reflexivity].
    - destruct Hok as [Hok1 Hok2].
      apply (IH1 Hok1 n _ (fun u1 => wpTerm scope t2 (fun u2 => k1 (TAdd u1 u2))) Γ μ Θ ψ HI).
      intros n1 Γ1 Θ1 a1 Hn1 HI1 Hs1 La1 Ha1. cbv beta.
      apply (IH2 Hok2 n1 _ (fun u2 => k1 (TAdd (pterm t1) u2)) Γ1 μ Θ1 ψ HI1).
      intros n2 Γ2 Θ2 a2 Hn2 HI2 Hs2 La2 Ha2. cbv beta.
      apply (sim_prim_int n2 μ Θ2 Γ2 PAdd [a1; a2] _ ψ (fun ρ => aint ρ a1 + aint ρ a2) _ HI2).
      + intros ρ. apply prim_pre_add.
      + intros ρ _. apply prim_post_add.
      + intros ρ ρ' E.
        rewrite (aint_below n2 a1 ρ ρ' (atom_low_mono n1 n2 a1 Hn2 La1) E), (aint_below n2 a2 ρ ρ' La2 E).
        reflexivity.
      + intros Θ3 HI3 Hs3 Hv.
        apply (Hk (S n2) _ Θ3 (AVar (tmp_name n2))); [lia | exact HI3 | | apply low_tmp; lia | ].
        * intros ρ Hρ. apply Hs1, Hs2, Hs3, Hρ.
        * intros ρ Hρ. cbn [teval]. rewrite <- (Ha1 ρ (Hs2 ρ (Hs3 ρ Hρ))), <- (Ha2 ρ (Hs3 ρ Hρ)).
          exact (Hv ρ Hρ).
    - destruct Hok as [Hok1 Hok2].
      apply (IH1 Hok1 n _ (fun u1 => wpTerm scope t2 (fun u2 => k1 (TSub u1 u2))) Γ μ Θ ψ HI).
      intros n1 Γ1 Θ1 a1 Hn1 HI1 Hs1 La1 Ha1. cbv beta.
      apply (IH2 Hok2 n1 _ (fun u2 => k1 (TSub (pterm t1) u2)) Γ1 μ Θ1 ψ HI1).
      intros n2 Γ2 Θ2 a2 Hn2 HI2 Hs2 La2 Ha2. cbv beta.
      apply (sim_prim_int n2 μ Θ2 Γ2 PSub [a1; a2] _ ψ (fun ρ => aint ρ a1 - aint ρ a2) _ HI2).
      + intros ρ. apply prim_pre_sub.
      + intros ρ _. apply prim_post_sub.
      + intros ρ ρ' E.
        rewrite (aint_below n2 a1 ρ ρ' (atom_low_mono n1 n2 a1 Hn2 La1) E), (aint_below n2 a2 ρ ρ' La2 E).
        reflexivity.
      + intros Θ3 HI3 Hs3 Hv.
        apply (Hk (S n2) _ Θ3 (AVar (tmp_name n2))); [lia | exact HI3 | | apply low_tmp; lia | ].
        * intros ρ Hρ. apply Hs1, Hs2, Hs3, Hρ.
        * intros ρ Hρ. cbn [teval]. rewrite <- (Ha1 ρ (Hs2 ρ (Hs3 ρ Hρ))), <- (Ha2 ρ (Hs3 ρ Hρ)).
          exact (Hv ρ Hρ).
    - apply (sim_read_arr n μ Θ Γ a _ ψ _ HI Hok). intros Θ1 HI1 Hs1 Hv1.
      apply (sim_prim_int (S n) μ Θ1 _ PLength [AVar (tmp_name n)] _ ψ (fun ρ => vlen ρ (tmp_name n)) _ HI1).
      + intros ρ. apply prim_pre_length.
      + intros ρ Hρ. pose proof (inv_nonneg (S n) μ Θ1 HI1 ρ Hρ (tmp_name n)) as Hl.
        split; [intros H; apply prim_post_length in H; tauto | ].
        intros E. apply prim_post_length. split; [exact E | rewrite E; exact Hl].
      + intros ρ ρ' E. apply (proj2 (proj2 E)), low_tmp. lia.
      + intros Θ2 HI2 Hs2 Hv2.
        apply (Hk (S (S n)) _ Θ2 (AVar (tmp_name (S n)))); [lia | exact HI2 | | apply low_tmp; lia | ].
        * intros ρ Hρ. apply Hs1, Hs2, Hρ.
        * intros ρ Hρ. cbn [teval]. rewrite <- (Hv1 ρ (Hs2 ρ Hρ)). exact (Hv2 ρ Hρ).
    - destruct Hok as ((N & ->) & Ha & Hi).
      apply (IH Hi n _ (fun u => WAnd (WGoal (LPre scope (prim_name PGet) (rd_name N)) (bounds u a))
                                    (WAll (rd_name N) (k1 (TVar (rd_name N))))) Γ μ Θ ψ HI).
      intros n1 Γ1 Θ1 ai Hn1 HI1 Hs1 Lai Hai. cbv beta.
      apply (sim_read_arr n1 μ Θ1 Γ1 a _ ψ _ HI1 Ha). intros Θ2 HI2 Hs2 Hv2.
      cbn [windex]. apply sim_goal.
      + intros ρ Hρ. split; intros H.
        * apply prim_pre_get in H. cbn [bounds holds teval].
          rewrite <- (Hai ρ (Hs2 ρ Hρ)), <- (Hv2 ρ Hρ). exact H.
        * apply prim_pre_get. cbn [bounds holds teval] in H.
          rewrite <- (Hai ρ (Hs2 ρ Hρ)), <- (Hv2 ρ Hρ) in H. exact H.
      + apply sim_imp_true; [intros ρ; apply prim_post_get | ]. apply sim_all_r.
        apply (Hk (S n1) _ Θ2 (AVar (rd_name N))); [lia | exact HI2 | | | ].
        * intros ρ Hρ. apply Hs1, Hs2, Hρ.
        * apply low_class. intros j. rewrite classify_rd. discriminate.
        * intros ρ Hρ. symmetry. apply view_rd.
  Qed.

  (** *** Conditions *)

  Lemma two_sim : forall t1 t2, pure t1 = true -> pure t2 = true -> wterm_ok t1 -> wterm_ok t2 ->
    forall n (k2 : atom -> atom -> nat -> expr) k1 Γ μ Θ ψ, Inv n μ Θ ->
    (forall n' Γ' Θ' a1 a2, (n <= n')%nat -> Inv n' μ Θ' -> (forall ρ, Θ' ρ -> Θ ρ) ->
       (forall ρ, Θ' ρ -> aint ρ a1 = teval (view μ ρ) (pterm t1) /\ aint ρ a2 = teval (view μ ρ) (pterm t2)) ->
       sim Θ' μ (wi Γ' μ (k2 a1 a2 n') ψ) k1) ->
    sim Θ μ (wi Γ μ (trTerm t1 n (fun a1 n1 => trTerm t2 n1 (fun a2 n2 => k2 a1 a2 n2))) ψ) k1.
  Proof.
    intros t1 t2 Hp1 Hp2 Hok1 Hok2 n k2 k1 Γ μ Θ ψ HI Hk.
    pose proof (trTerm_sim t1 Hok1 n (fun a1 n1 => trTerm t2 n1 (fun a2 n2 => k2 a1 a2 n2))
                  (fun _ => k1) Γ μ Θ ψ HI) as H.
    rewrite (wpTerm_pure scope t1 _ Hp1) in H. apply H. clear H.
    intros n1 Γ1 Θ1 a1 Hn1 HI1 Hs1 _ Ha1. cbv beta.
    pose proof (trTerm_sim t2 Hok2 n1 (fun a2 n2 => k2 a1 a2 n2) (fun _ => k1) Γ1 μ Θ1 ψ HI1) as H.
    rewrite (wpTerm_pure scope t2 _ Hp2) in H. apply H. clear H.
    intros n2 Γ2 Θ2 a2 Hn2 HI2 Hs2 _ Ha2. cbv beta.
    apply (Hk n2 Γ2 Θ2 a1 a2); [lia | exact HI2 | intros ρ Hρ; apply Hs1, Hs2, Hρ | ].
    intros ρ Hρ. split; [apply Ha1, Hs2, Hρ | apply Ha2, Hρ].
  Qed.

  Lemma trCond_sim : forall b, wcond_ok b ->
    forall n k2 k1 Γ μ Θ ψ, Inv n μ Θ ->
    (forall n' Γ' Θ' cnd, (n <= n')%nat -> Inv n' μ Θ' -> (forall ρ, Θ' ρ -> Θ ρ) ->
       (forall ρ, Θ' ρ -> (holds ki ρ (cond_formula cnd) <-> holds ki (view μ ρ) (wcond_formula b))) ->
       sim Θ' μ (wi Γ' μ (k2 cnd n') ψ) k1) ->
    sim Θ μ (wi Γ μ (trCond b n k2) ψ) k1.
  Proof.
    intros b [Hp Hok] n k2 k1 Γ μ Θ ψ HI Hk.
    destruct b as [t1 t2 | t1 t2 | t1 t2]; cbn [cond_pure] in Hp; apply andb_prop in Hp as [Hp1 Hp2];
      destruct Hok as [Hok1 Hok2]; cbv beta iota zeta delta [trCond];
      [ apply (two_sim t1 t2 Hp1 Hp2 Hok1 Hok2 n (fun a1 a2 => k2 (CCmp CLt a1 a2)) k1 Γ μ Θ ψ HI)
      | apply (two_sim t1 t2 Hp1 Hp2 Hok1 Hok2 n (fun a1 a2 => k2 (CCmp CLe a1 a2)) k1 Γ μ Θ ψ HI)
      | apply (two_sim t1 t2 Hp1 Hp2 Hok1 Hok2 n (fun a1 a2 => k2 (CCmp CEq a1 a2)) k1 Γ μ Θ ψ HI) ];
      intros n' Γ' Θ' a1 a2 Hn HI' Hs Ha; cbv beta;
      apply (Hk n' Γ' Θ' _ Hn HI' Hs); intros ρ Hρ; destruct (Ha ρ Hρ) as [E1 E2];
      cbn [cond_formula wcond_formula holds]; unfold aint in E1, E2; rewrite E1, E2; reflexivity.
  Qed.

  (** A condition reads the variables of Δ only. *)
  Lemma pterm_agree : forall t ρ1 ρ2, wterm_ok t -> pure t = true ->
    (forall y, assoc y Δ = Some TyInt -> vint ρ1 y = vint ρ2 y) ->
    (forall y, assoc y Δ = Some TyArr -> vlen ρ1 y = vlen ρ2 y) ->
    teval ρ1 (pterm t) = teval ρ2 (pterm t).
  Proof.
    intros t ρ1 ρ2 Hok Hp Hi Hl.
    induction t as [x | z | t1 IH1 t2 IH2 | t1 IH1 t2 IH2 | a | r a i IH];
      cbn [wterm_ok pure pterm teval] in *; try discriminate Hp.
    - apply Hi, Hok.
    - reflexivity.
    - apply andb_prop in Hp as [Hp1 Hp2]. destruct Hok as [Hok1 Hok2]. now rewrite IH1, IH2.
    - apply andb_prop in Hp as [Hp1 Hp2]. destruct Hok as [Hok1 Hok2]. now rewrite IH1, IH2.
    - apply Hl, Hok.
  Qed.

  Lemma wcond_agree : forall b ρ1 ρ2, wcond_ok b ->
    (forall y, assoc y Δ = Some TyInt -> vint ρ1 y = vint ρ2 y) ->
    (forall y, assoc y Δ = Some TyArr -> vlen ρ1 y = vlen ρ2 y) ->
    holds ki ρ1 (wcond_formula b) <-> holds ki ρ2 (wcond_formula b).
  Proof.
    intros b ρ1 ρ2 [Hp Hok] Hi Hl.
    destruct b as [t1 t2 | t1 t2 | t1 t2]; cbn [cond_pure] in Hp; apply andb_prop in Hp as [Hp1 Hp2];
      destruct Hok as [Hok1 Hok2]; cbn [wcond_formula holds];
      rewrite (pterm_agree t1 ρ1 ρ2 Hok1 Hp1 Hi Hl), (pterm_agree t2 ρ1 ρ2 Hok2 Hp2 Hi Hl); reflexivity.
  Qed.

  (** *** Calls of procedures *)

  Lemma sim_proc_call : forall n μ Θ Γ r p pr e ψ k1,
    Inv n μ Θ -> copy_base r = true -> proc_fact p pr ->
    (forall Θ', Inv n (cur_call μ r (pr_mod pr)) Θ' -> (forall ρ, Θ' ρ -> Θ ρ) ->
       sim Θ' (cur_call μ r (pr_mod pr)) (wi ((r, TyUnit) :: Γ) (cur_call μ r (pr_mod pr)) e ψ) k1) ->
    sim Θ μ (wi Γ μ (ECall r p [] [] e) ψ)
      (WAnd (WGoal (LPre scope p r) (fconj (pr_pre pr)))
            (WAll r (walls (map (copy_name r) (pr_mod pr))
               (WImp (fsubst (call_subst Δ r (pr_mod pr)) (pr_post pr))
                     (wsubst (copy_subst Δ r (pr_mod pr)) k1))))).
  Proof.
    intros n μ Θ Γ r p pr e ψ k1 HI Hr (((fd & Hfd & Hps & Hret) & Hc) & Hpre & Hpost) Hk.
    cbn [windex]. rewrite Hfd. cbv beta iota. rewrite Hc, Hps, Hret. cbn [hc_mod].
    apply (sim_call Θ μ (cur_call μ r (pr_mod pr))
             (fun ρ => holds ki (view μ ρ) (fsubst (call_subst Δ r (pr_mod pr)) (pr_post pr)))).
    - intros ρ _. unfold call_pre. cbn [hc_pre]. rewrite !holds_fconj, Forall_map. apply Forall_iff.
      intros q Hq. cbv beta.
      apply state_view; [exact (inv_arr n μ Θ HI) | exact (proj1 (Forall_forall _ _) Hpre q Hq)].
    - intros ρ _. exact (call_post_view μ ρ r (pr_mod pr) (pr_post pr) (inv_arr n μ Θ HI) Hr Hpost).
    - intros ρ _. reflexivity.
    - intros ρ. apply view_copies, Hr.
    - apply Hk; [apply inv_call; [apply inv_view, HI | exact Hr] | intros ρ [H _]; exact H].
  Qed.

  (** *** Loops *)

  Lemma gv_delta : forall c y U, assoc y (ghost_vars Δ Rs c) = Some U -> assoc y Δ = Some U.
  Proof.
    intros c y U H. apply assoc_some_In in H. unfold ghost_vars in H. apply filter_In in H as [H _].
    exact (delta_assoc Δ HΔ y U H).
  Qed.

  Lemma gv_ty : forall c y U, In (y, U) (ghost_vars Δ Rs c) -> U = TyInt \/ U = TyArr.
  Proof.
    intros c y U H. unfold ghost_vars in H. apply filter_In in H as [H _].
    exact (delta_ty Δ HΔ y U (delta_assoc Δ HΔ y U H)).
  Qed.

  Lemma gv_uses : forall c y U, assoc y Δ = Some U -> uses_old (loop_facts Rs c) y = true ->
    assoc y (ghost_vars Δ Rs c) = Some U.
  Proof.
    intros c y U Hy Hu. unfold ghost_vars.
    exact (assoc_filter_fst (uses_old (loop_facts Rs c)) Δ y U Hy Hu).
  Qed.

  (** The ghost argument of a loop for [gh.y] is the entry value of [y]. *)
  Lemma gimg_oimg : forall y a, var_name y = true -> oimg m y = Some a -> gimg (inloop m) y = a.
  Proof.
    intros y a Hv H. unfold gimg, ghost_atom. destruct m; cbn [oimg inloop] in *; [discriminate H | | ].
    - rewrite (classify_old y Hv). now injection H.
    - rewrite (classify_gh y Hv). now injection H.
  Qed.

  Lemma ghosts_view : forall c ρ s y U a, assoc y (ghost_vars Δ Rs c) = Some U -> oimg m y = Some a ->
    match U with
    | TyInt => aint ρ a = vint (subst_val (bind_state (ghost_vars Δ Rs c) gh_name (gimg (inloop m)) s) ρ) (gh_name y)
    | _ => alen ρ a = vlen (subst_val (bind_state (ghost_vars Δ Rs c) gh_name (gimg (inloop m)) s) ρ) (gh_name y)
    end.
  Proof.
    intros c ρ s y U a Hy Ha. pose proof (gv_delta c y U Hy) as Hd.
    destruct (delta_var Δ HΔ y U Hd) as [_ Hv]. pose proof (gimg_oimg y a Hv Ha) as Eg.
    destruct (delta_ty Δ HΔ y U Hd) as [-> | ->].
    - rewrite (layer_int _ gh_name (gimg (inloop m)) s ρ y gh_name_inj Hy), Eg. reflexivity.
    - assert (Ew : exists w, a = AVar w).
      { unfold oimg in Ha. destruct m; [discriminate Ha | injection Ha as <-; eauto | injection Ha as <-; eauto]. }
      destruct Ew as (w & ->).
      rewrite (layer_arr _ gh_name (gimg (inloop m)) s ρ y w gh_name_inj Hy Eg). reflexivity.
  Qed.

  (** A formula of a loop under the substitutions of its contract:
      [old.y ↦ gh.y], then the current names and the ghost arguments. *)
  Lemma loop_formula : forall c ρ μ s0 p,
    arrs μ -> scoped (ictx m Δ) p ->
    (forall y, In (old_name y) (fnames p) -> uses_old (loop_facts Rs c) y = true) ->
    (forall y U a, assoc y (ghost_vars Δ Rs c) = Some U -> oimg m y = Some a ->
       match U with
       | TyInt => aint ρ a = vint (subst_val s0 ρ) (gh_name y)
       | _ => alen ρ a = vlen (subst_val s0 ρ) (gh_name y)
       end) ->
    holds ki ρ (fsubst (bind_state Δ (fun y => y) (cur_get μ) s0) (fsubst (old_to_gh (ghost_vars Δ Rs c)) p))
    <-> holds ki (view μ ρ) p.
  Proof.
    intros c ρ μ s0 p Harr Hsc Hold Hs0. destruct (view_state μ ρ Harr) as [Hi Ha].
    apply (loop_layer Δ HΔ ki (ictx m Δ) (ghost_vars Δ Rs c) ρ (view μ ρ) (cur_get μ) s0 p Hsc (gv_ty c));
      [ | exact Hi | exact Ha].
    intros x U Hin Hx.
    assert (Hcase : assoc x Δ = Some U \/ (m <> VMain /\ exists y, x = old_name y /\ assoc y Δ = Some U)).
    { destruct m; cbn [ictx] in Hin; [left; exact (delta_assoc Δ HΔ x U Hin) | | ];
        (apply in_app_or in Hin as [Hin | Hin]; [left; exact (delta_assoc Δ HΔ x U Hin) | right; split; [discriminate | ]];
         unfold old_ctx in Hin; apply in_map_iff in Hin as ([y T] & E & Hy); cbn [fst snd] in E;
         injection E as <- <-; exists y; split; [reflexivity | exact (delta_assoc Δ HΔ y T Hy)]). }
    destruct Hcase as [Hd | (Hm & y & -> & Hy)]; [left; exact Hd | right].
    exists y. split; [reflexivity | ].
    pose proof (gv_uses c y U Hy (Hold y Hx)) as Hg. split; [exact Hg | ].
    assert (Ea : exists a, oimg m y = Some a).
    { unfold oimg. destruct m; [exfalso; apply Hm; reflexivity | eauto | eauto]. }
    destruct Ea as (a & Ea). specialize (Hs0 y U a Hg Ea).
    destruct (delta_ty Δ HΔ y U Hy) as [-> | ->].
    - rewrite (view_old_int μ ρ y a Hy Ea). exact Hs0.
    - rewrite (view_old_arr μ ρ y a Hy Ea). exact Hs0.
  Qed.

  (** The condition of a loop under the same substitutions. *)
  Lemma loop_cond : forall c ρ μ s0 b, arrs μ -> wcond_ok b ->
    holds ki ρ (fsubst (bind_state Δ (fun y => y) (cur_get μ) s0)
                  (fsubst (old_to_gh (ghost_vars Δ Rs c)) (wcond_formula b)))
    <-> holds ki (view μ ρ) (wcond_formula b).
  Proof.
    intros c ρ μ s0 b Harr Hb. rewrite holds_subst2. destruct (view_state μ ρ Harr) as [Hi Ha].
    assert (Hmiss : forall y U, assoc y Δ = Some U ->
              forall y', has y' (ghost_vars Δ Rs c) = true -> y <> old_name y').
    { intros y U Hy y' _ E. destruct (delta_var Δ HΔ y U Hy) as [Hp _].
      rewrite E, old_not_plain in Hp. discriminate Hp. }
    rewrite (old_to_gh_state _ (gv_ty c)).
    apply (wcond_agree b _ _ Hb).
    - intros y Hy.
      rewrite (proj1 (layer_miss _ old_name _ subst_empty _ y (Hmiss y TyInt Hy))), subst_empty_int.
      pose proof (layer_int Δ (fun y => y) (cur_get μ) s0 ρ y id_inj Hy) as E. cbn beta in E.
      rewrite E. symmetry. apply Hi, Hy.
    - intros y Hy.
      rewrite (proj2 (layer_miss _ old_name _ subst_empty _ y (Hmiss y TyArr Hy))), subst_empty_len.
      destruct (Ha y Hy) as (w & Ew & El).
      pose proof (layer_arr Δ (fun y => y) (cur_get μ) s0 ρ y w id_inj Hy Ew) as E. cbn beta in E.
      rewrite E. symmetry. exact El.
  Qed.

  Lemma loop_post_formula : forall c ρ μ s0 inv b, arrs μ -> wcond_ok b -> scoped (ictx m Δ) inv ->
    (forall y, In (old_name y) (fnames inv) -> uses_old (loop_facts Rs c) y = true) ->
    (forall y U a, assoc y (ghost_vars Δ Rs c) = Some U -> oimg m y = Some a ->
       match U with
       | TyInt => aint ρ a = vint (subst_val s0 ρ) (gh_name y)
       | _ => alen ρ a = vlen (subst_val s0 ρ) (gh_name y)
       end) ->
    holds ki ρ (fsubst (bind_state Δ (fun y => y) (cur_get μ) s0)
                  (fsubst (old_to_gh (ghost_vars Δ Rs c)) (fand inv (FNot (wcond_formula b)))))
    <-> holds ki (view μ ρ) (fand inv (FNot (wcond_formula b))).
  Proof.
    intros c ρ μ s0 inv b Harr Hb Hsc Hold Hs0.
    rewrite holds_post_split, holds_fand_not, (loop_formula c ρ μ s0 inv Harr Hsc Hold Hs0),
      (loop_cond c ρ μ s0 b Harr Hb).
    reflexivity.
  Qed.

  (** A hypothesis of the body of a loop procedure, at its start. *)
  Lemma loop_hyp_view : forall c ρ p, m = VLoop -> scoped (ictx m Δ) p ->
    (forall y, In (old_name y) (fnames p) -> uses_old (loop_facts Rs c) y = true) ->
    holds ki ρ (fsubst (old_to_gh (ghost_vars Δ Rs c)) p) <-> holds ki (view [] ρ) p.
  Proof.
    intros c ρ p Hm Hsc Hold.
    transitivity (holds ki ρ (fsubst (bind_state Δ (fun y => y) (cur_get []) subst_empty)
                               (fsubst (old_to_gh (ghost_vars Δ Rs c)) p))).
    - rewrite (holds_subst ki (bind_state Δ (fun y => y) (cur_get []) subst_empty)).
      apply holds_veq, veq_sym. exact (bind_id_veq Δ ρ).
    - apply (loop_formula c ρ [] subst_empty p arrs_nil Hsc Hold).
      intros y U a Hy Ha. rewrite Hm in Ha. cbn [oimg] in Ha. injection Ha as <-.
      destruct U; reflexivity.
  Qed.

  (** The precondition of the procedure of a loop at its call is I ∧ R. *)
  Lemma loop_pre_view : forall r lp b inv body μ ρ gs,
    arrs μ -> Forall (scoped (ictx m Δ)) (inv :: known_R Rs lp) ->
    gs = ghost_args (inloop m) (ghost_vars Δ Rs (CWhile r lp b inv body)) ->
    holds ki ρ (call_pre Δ μ (loop_contract procs Δ Rs (CWhile r lp b inv body)) [] [] gs)
    <-> holds ki (view μ ρ) (fconj (inv :: known_R Rs lp)).
  Proof.
    intros r lp b inv body μ ρ gs Harr Hsc ->.
    unfold call_pre, call_args. cbn [loop_contract hc_pre hc_ghost inst_subst].
    rewrite bind_ghosts_state, !holds_fconj, !Forall_map. apply Forall_iff. intros p Hp. cbv beta.
    apply (loop_formula (CWhile r lp b inv body) ρ μ _ p Harr).
    - exact (proj1 (Forall_forall _ _) Hsc p Hp).
    - intros y Hy. apply (uses_old_in _ p y); [ | exact Hy]. cbn [loop_facts].
      destruct Hp as [<- | Hp]; [now left | right; apply in_or_app; now left].
    - intros y U a Hy Ha. exact (ghosts_view (CWhile r lp b inv body) ρ subst_empty y U a Hy Ha).
  Qed.

  (** Its postcondition after the call is I ∧ ¬b. *)
  Lemma loop_post_view : forall r lp b inv body μ0 μ ρ x gs,
    arrs μ -> wcond_ok b -> Forall (scoped (ictx m Δ)) (inv :: known_R Rs lp) ->
    gs = ghost_args (inloop m) (ghost_vars Δ Rs (CWhile r lp b inv body)) ->
    holds ki ρ (call_post Δ μ0 μ (loop_contract procs Δ Rs (CWhile r lp b inv body)) [] TyUnit [] gs x)
    <-> holds ki (view μ ρ) (fand inv (FNot (wcond_formula b))).
  Proof.
    intros r lp b inv body μ0 μ ρ x gs Harr Hb Hsc ->.
    unfold call_post, call_args. cbn [loop_contract hc_post hc_ghost inst_subst res_subst bind_atom].
    rewrite bind_ghosts_state.
    apply (loop_post_formula (CWhile r lp b inv body) ρ μ _ inv b Harr Hb (Forall_inv Hsc)).
    - intros y Hy. apply (uses_old_in _ inv y); [cbn [loop_facts]; now left | exact Hy].
    - intros y U a Hy Ha.
      pose proof (ghosts_view (CWhile r lp b inv body) ρ subst_empty y U a Hy Ha) as G.
      destruct (layer_miss Δ old_name (cur_get μ0)
                  (bind_state (ghost_vars Δ Rs (CWhile r lp b inv body)) gh_name (gimg (inloop m)) subst_empty)
                  ρ (gh_name y) (fun y' _ => gh_not_old y y')) as [Ei El].
      destruct U; cbv iota in G |- *; rewrite ?Ei, ?El; exact G.
  Qed.

  (** The same postcondition at the end of the body of the loop. *)
  Lemma loop_ret_view : forall r lp b inv body μ ρ,
    m = VLoop -> arrs μ -> wcond_ok b -> Forall (scoped (ictx m Δ)) (inv :: known_R Rs lp) ->
    holds ki ρ (ret_goal Δ μ TyUnit AUnit (hc_post (loop_contract procs Δ Rs (CWhile r lp b inv body))))
    <-> holds ki (view μ ρ) (fand inv (FNot (wcond_formula b))).
  Proof.
    intros r lp b inv body μ ρ Hm Harr Hb Hsc.
    unfold ret_goal. cbn [loop_contract hc_post bind_atom].
    apply (loop_post_formula (CWhile r lp b inv body) ρ μ _ inv b Harr Hb (Forall_inv Hsc)).
    - intros y Hy. apply (uses_old_in _ inv y); [cbn [loop_facts]; now left | exact Hy].
    - intros y U a Hy Ha. rewrite Hm in Ha. cbn [oimg] in Ha. injection Ha as <-.
      destruct (layer_miss Δ old_name (fun y => AVar y) subst_empty ρ (gh_name y)
                  (fun y' _ => gh_not_old y y')) as [Ei El].
      destruct U; cbv iota; rewrite ?Ei, ?El; reflexivity.
  Qed.

  Lemma sim_loop_call : forall n μ Θ Γ r lp b inv body e ψ k1,
    Inv n μ Θ -> copy_base r = true -> wcond_ok b -> loop_fact (CWhile r lp b inv body) ->
    (forall Θ', Inv n (cur_call μ r (wmods procs body)) Θ' -> (forall ρ, Θ' ρ -> Θ ρ) ->
       sim Θ' (cur_call μ r (wmods procs body))
           (wi ((r, TyUnit) :: Γ) (cur_call μ r (wmods procs body)) e ψ) k1) ->
    sim Θ μ (wi Γ μ (ECall r lp [] (ghost_args (inloop m) (ghost_vars Δ Rs (CWhile r lp b inv body))) e) ψ)
      (WAnd (WGoal (LPre scope lp r) (fconj (inv :: known_R Rs lp)))
            (WAll r (walls (map (copy_name r) (wmods procs body))
               (WImp (fsubst (copy_subst Δ r (wmods procs body)) (fand inv (FNot (wcond_formula b))))
                     (wsubst (copy_subst Δ r (wmods procs body)) k1))))).
  Proof.
    intros n μ Θ Γ r lp b inv body e ψ k1 HI Hr Hb (((fd & Hfd & Hps & Hret) & Hc) & Hsc) Hk.
    cbn [windex]. rewrite Hfd. cbv beta iota. rewrite Hc, Hps, Hret.
    replace (hc_mod (loop_contract procs Δ Rs (CWhile r lp b inv body))) with (wmods procs body) by reflexivity.
    apply (sim_call Θ μ (cur_call μ r (wmods procs body))
             (fun ρ => holds ki (view μ ρ)
                         (fsubst (copy_subst Δ r (wmods procs body)) (fand inv (FNot (wcond_formula b)))))).
    - intros ρ _. exact (loop_pre_view r lp b inv body μ ρ _ (inv_arr n μ Θ HI) Hsc eq_refl).
    - intros ρ _. cbv beta.
      etransitivity;
        [ exact (loop_post_view r lp b inv body μ (cur_call μ r (wmods procs body)) ρ r _
                   (inv_arr n _ _ (inv_call n μ Θ r (wmods procs body) HI Hr)) Hb Hsc eq_refl) | ].
      rewrite holds_subst. apply holds_veq, veq_sym, view_copies, Hr.
    - intros ρ _. reflexivity.
    - intros ρ. apply view_copies, Hr.
    - apply Hk; [apply inv_call; [apply inv_view, HI | exact Hr] | intros ρ [H _]; exact H].
  Qed.

  (** The call of the loop at the end of its body: the goal is I, R
      holds as on entry, and the postcondition of the call is that of
      the body. *)
  Lemma sim_loop_tail : forall n μ Θ Γ r lp b inv body gs l,
    m = VLoop -> Inv n μ Θ -> copy_base r = true -> wcond_ok b -> loop_fact (CWhile r lp b inv body) ->
    gs = ghost_args (inloop m) (ghost_vars Δ Rs (CWhile r lp b inv body)) ->
    (forall ρ, Θ ρ -> Forall (holds ki (view μ ρ)) (known_R Rs lp)) ->
    sim Θ μ (wi Γ μ (ECall r lp [] gs (ERet AUnit)) (hc_post (loop_contract procs Δ Rs (CWhile r lp b inv body))))
            (WGoal l inv).
  Proof.
    intros n μ Θ Γ r lp b inv body gs l Hm HI Hr Hb (((fd & Hfd & Hps & Hret) & Hc) & Hsc) Hgs HR.
    cbn [windex]. rewrite Hfd. cbv beta iota. rewrite Hc, Hps, Hret.
    replace (hc_mod (loop_contract procs Δ Rs (CWhile r lp b inv body))) with (wmods procs body) by reflexivity.
    pose proof (inv_arr n μ Θ HI) as Harr.
    pose proof (inv_arr n _ _ (inv_call n μ Θ r (wmods procs body) HI Hr)) as Harr'.
    unfold sim, vall, aall. cbn [wsem]. split.
    - intros H ρ Hρ. destruct (H ρ Hρ) as [Hpre _].
      apply (proj1 (loop_pre_view r lp b inv body μ ρ gs Harr Hsc Hgs)) in Hpre.
      apply (proj1 (holds_fconj ki _ _)) in Hpre. exact (Forall_inv Hpre).
    - intros H ρ Hρ. split.
      + apply (proj2 (loop_pre_view r lp b inv body μ ρ gs Harr Hsc Hgs)). apply (proj2 (holds_fconj ki _ _)).
        constructor; [exact (H ρ Hρ) | exact (HR ρ Hρ)].
      + apply (proj2 (wsem_walls ki ρ _ _)). cbn [wsem]. intros Hpost.
        apply (proj1 (loop_post_view r lp b inv body μ _ ρ r gs Harr' Hb Hsc Hgs)) in Hpost.
        apply (proj2 (loop_ret_view r lp b inv body _ ρ Hm Harr' Hb Hsc)). exact Hpost.
  Qed.

  (** *** Commands *)

  Lemma tr_sim : forall il, il = inloop m -> forall c, wcmd_ok c ->
    forall n K k1 Γ μ Θ ψ, Inv n μ Θ ->
    (forall n' Γ' μ' Θ', Inv n' μ' Θ' -> (forall ρ, Θ' ρ -> Θ ρ) ->
       (forall y, ~ In y (wmod procs c) -> cur_get μ' y = cur_get μ y) ->
       sim Θ' μ' (wi Γ' μ' (K n') ψ) k1) ->
    sim Θ μ (wi Γ μ (tr Δ Rs il c n K) ψ) (wp procs Δ Rs true scope c k1).
  Proof.
    intros il ->.
    induction c as [ | x t | a i t | a | c1 IH1 c2 IH2 | b c1 IH1 c2 IH2 | r lp b inv body _ | r p];
      intros Hok n K k1 Γ μ Θ ψ HI HK; cbn [wcmd_ok cmd_ok] in Hok; cbn [tr wp wmod] in *.
    - apply (HK n Γ μ Θ HI); [auto | reflexivity].
    - destruct Hok as [[Hx Ht] | [Hx (b & -> & Hb)]].
      + replace (state_type Δ x) with TyInt by (unfold state_type; now rewrite Hx). cbv beta iota.
        apply (trTerm_sim t Ht n _ (fun u => wsubst (add_int x u subst_empty) k1) Γ μ Θ ψ HI).
        intros n' Γ' Θ' a Hn HI' Hs La Ha. cbv beta. cbn [windex].
        apply (sim_subst Θ' μ (cur_set μ x a)).
        * intros ρ Hρ. apply (view_assign μ ρ x (pterm t) a Hx). symmetry. apply Ha, Hρ.
        * apply (HK n' Γ' (cur_set μ x a) Θ'); [ | exact Hs | ].
          -- apply inv_set; [exact HI' | exact La | intros E; congruence].
          -- intros y Hy. apply cur_get_set_neq. intros ->. apply Hy. now left.
      + replace (state_type Δ x) with TyArr by (unfold state_type; now rewrite Hx). cbv beta iota.
        cbn [trTerm]. apply (sim_read_arr n μ Θ Γ b _ ψ _ HI Hb). intros Θ' HI' Hs Hv. cbn [windex].
        destruct (inv_arr n μ Θ HI b Hb) as (w & Ew).
        apply (sim_subst Θ' μ (cur_set μ x (AVar (tmp_name n)))).
        * intros ρ Hρ. apply (view_assign_arr μ ρ x b w (tmp_name n) Hx Hb Ew).
          rewrite (Hv ρ Hρ), (view_arr μ ρ b Hb), Ew. reflexivity.
        * apply (HK (S n) _ (cur_set μ x (AVar (tmp_name n))) Θ'); [ | exact Hs | ].
          -- apply inv_set; [exact HI' | apply low_tmp; lia | intros _; eauto].
          -- intros y Hy. apply cur_get_set_neq. intros ->. apply Hy. now left.
    - destruct Hok as (Ha & Hi & Ht).
      apply (trTerm_sim i Hi n _
               (fun u => wpTerm scope t (fun _ => WAnd (WGoal (LPre scope (prim_name PSet) a) (bounds u a)) k1))
               Γ μ Θ ψ HI).
      intros n1 Γ1 Θ1 ai Hn1 HI1 Hs1 Lai Hai. cbv beta.
      apply (trTerm_sim t Ht n1 _
               (fun _ => WAnd (WGoal (LPre scope (prim_name PSet) a) (bounds (pterm i) a)) k1) Γ1 μ Θ1 ψ HI1).
      intros n2 Γ2 Θ2 av Hn2 HI2 Hs2 Lav Hav. cbv beta.
      apply (sim_read_arr n2 μ Θ2 Γ2 a _ ψ _ HI2 Ha). intros Θ3 HI3 Hs3 Hv3.
      cbn [windex]. apply sim_goal.
      + intros ρ Hρ. split; intros H.
        * apply prim_pre_set in H. cbn [bounds holds teval].
          rewrite <- (Hai ρ (Hs2 ρ (Hs3 ρ Hρ))), <- (Hv3 ρ Hρ). exact H.
        * apply prim_pre_set. cbn [bounds holds teval] in H.
          rewrite <- (Hai ρ (Hs2 ρ (Hs3 ρ Hρ))), <- (Hv3 ρ Hρ) in H. exact H.
      + apply (sim_let_len (S n2) μ Θ3 _ (fun ρ => vlen ρ (tmp_name n2))); [exact HI3 | | | | ].
        * intros ρ _. apply prim_post_set.
        * intros ρ ρ' E. apply (proj2 (proj2 E)), low_tmp. lia.
        * intros ρ Hρ. exact (inv_nonneg (S n2) μ Θ3 HI3 ρ Hρ (tmp_name n2)).
        * intros HI4.
          apply (sim_veq _ μ (cur_set μ a (AVar (tmp_name (S n2))))).
          -- intros ρ [Hρ E]. apply (view_set μ ρ a _ Ha). rewrite E, (Hv3 ρ Hρ). apply view_arr, Ha.
          -- apply (HK (S (S n2)) _ (cur_set μ a (AVar (tmp_name (S n2)))) _).
             ++ apply inv_set; [exact HI4 | apply low_tmp; lia | intros _; eauto].
             ++ intros ρ [Hρ _]. apply Hs1, Hs2, Hs3, Hρ.
             ++ intros y Hy. apply cur_get_set_neq. intros ->. apply Hy. now left.
    - apply (sim_read_arr n μ Θ Γ a _ ψ _ HI Hok). intros Θ1 HI1 Hs1 Hv1.
      cbn [windex]. apply sim_goal_cond.
      + intros ρ Hρ. split; intros H.
        * apply prim_pre_pop in H. cbn [holds teval]. rewrite <- (Hv1 ρ Hρ). exact H.
        * apply prim_pre_pop. cbn [holds teval] in H. rewrite <- (Hv1 ρ Hρ) in H. exact H.
      + intros G.
        apply (sim_let_len (S n) μ Θ1 _ (fun ρ => vlen ρ (tmp_name n) - 1)); [exact HI1 | | | | ].
        * intros ρ _. apply prim_post_pop.
        * intros ρ ρ' E. rewrite (proj2 (proj2 E) (tmp_name n) (low_tmp (S n) n (le_n _))). reflexivity.
        * intros ρ Hρ. pose proof (proj1 (prim_pre_pop ki ρ (tmp_name n)) (G ρ Hρ)). lia.
        * intros HI2.
          apply (sim_node _ μ (cur_set μ a (AVar (tmp_name (S n))))).
          -- intros ρ [Hρ E]. apply (view_pop μ ρ a _ Hok).
             rewrite E, (Hv1 ρ Hρ), (view_arr μ ρ a Hok). reflexivity.
          -- apply (HK (S (S n)) _ (cur_set μ a (AVar (tmp_name (S n)))) _).
             ++ apply inv_set; [exact HI2 | apply low_tmp; lia | intros _; eauto].
             ++ intros ρ [Hρ _]. apply Hs1, Hρ.
             ++ intros y Hy. apply cur_get_set_neq. intros ->. apply Hy. now left.
    - destruct Hok as [H1 H2].
      apply (IH1 H1 n _ (wp procs Δ Rs true scope c2 k1) Γ μ Θ ψ HI).
      intros n1 Γ1 μ1 Θ1 HI1 Hs1 Hf1. cbv beta.
      apply (IH2 H2 n1 K k1 Γ1 μ1 Θ1 ψ HI1).
      intros n2 Γ2 μ2 Θ2 HI2 Hs2 Hf2.
      apply (HK n2 Γ2 μ2 Θ2 HI2); [intros ρ Hρ; apply Hs1, Hs2, Hρ | ].
      intros y Hy. rewrite Hf2, Hf1; [reflexivity | | ]; intros Hin; apply Hy, in_or_app; auto.
    - destruct Hok as (Hb & H1 & H2).
      apply (trCond_sim b Hb n _ _ Γ μ Θ ψ HI).
      intros n1 Γ1 Θ1 cnd Hn1 HI1 Hs1 Hc. cbv beta. cbn [windex].
      apply sim_if; [exact Hc | | ].
      + apply (IH1 H1 n1 K k1 Γ1 μ _ ψ (inv_view n1 μ Θ1 _ HI1)).
        intros n2 Γ2 μ2 Θ2 HI2 Hs2 Hf2.
        apply (HK n2 Γ2 μ2 Θ2 HI2); [intros ρ Hρ; apply Hs1, (proj1 (Hs2 ρ Hρ)) | ].
        intros y Hy. apply Hf2. intros Hin. apply Hy, in_or_app. now left.
      + apply (IH2 H2 n1 K k1 Γ1 μ _ ψ (inv_view n1 μ Θ1 _ HI1)).
        intros n2 Γ2 μ2 Θ2 HI2 Hs2 Hf2.
        apply (HK n2 Γ2 μ2 Θ2 HI2); [intros ρ Hρ; apply Hs1, (proj1 (Hs2 ρ Hρ)) | ].
        intros y Hy. apply Hf2. intros Hin. apply Hy, in_or_app. now right.
    - destruct Hok as (Hr & Hb & Hf). unfold entry_goal. cbv beta iota.
      apply (sim_loop_call n μ Θ Γ r lp b inv body (K n) ψ k1 HI Hr Hb Hf).
      intros Θ' HI' Hs. apply (HK n _ _ Θ' HI' Hs).
      intros y Hy. apply cur_get_call_out. unfold wmods. intros Hin. apply Hy.
      apply nodup_In in Hin. exact Hin.
    - destruct Hok as (Hr & pr & Hfind & Hfact). rewrite Hfind. cbv beta iota.
      apply (sim_proc_call n μ Θ Γ r p pr (K n) ψ k1 HI Hr Hfact).
      intros Θ' HI' Hs. apply (HK n _ _ Θ' HI' Hs).
      intros y Hy. apply cur_get_call_out. unfold proc_mod in Hy. rewrite Hfind in Hy. exact Hy.
  Qed.

  (** *** Triples *)

  (** A triple: the body of the main command or of a procedure. *)
  Lemma triple_sim : forall c post Θ n μ Γ,
    wcmd_ok c -> Inv n μ Θ ->
    (forall μ' ρ, arrs μ' -> (holds ki ρ (ret_goal Δ μ' TyUnit AUnit post) <-> holds ki (view μ' ρ) post)) ->
    sim Θ μ (wi Γ μ (tr Δ Rs (inloop m) c n (fun _ => ERet AUnit)) post)
        (wp procs Δ Rs true scope c (WGoal (LResult scope) post)).
  Proof.
    intros c post Θ n μ Γ Hok HI Hret.
    apply (tr_sim (inloop m) eq_refl c Hok n _ _ Γ μ Θ post HI). intros n' Γ' μ' Θ' HI' _ _. cbv beta.
    cbn [windex]. apply sim_leaf. intros ρ _. exact (Hret μ' ρ (inv_arr n' μ' Θ' HI')).
  Qed.

  Lemma ret_main : forall post μ ρ, scoped Δ post -> arrs μ ->
    holds ki ρ (ret_goal Δ μ TyUnit AUnit post) <-> holds ki (view μ ρ) post.
  Proof. intros post μ ρ Hp Harr. unfold ret_goal. cbn [bind_atom]. apply state_view; assumption. Qed.

  Lemma ret_proc : forall post μ ρ, m = VProc -> scoped ((nu, TyUnit) :: Δ ++ old_ctx Δ) post -> arrs μ ->
    holds ki ρ (ret_goal Δ μ TyUnit AUnit post) <-> holds ki (view μ ρ) post.
  Proof.
    intros post μ ρ Hm Hp Harr. unfold ret_goal. cbn [bind_atom].
    assert (Eo : forall y, oimg m y = Some (AVar y)) by (intros y; rewrite Hm; reflexivity).
    destruct (view_state μ ρ Harr) as [Hi Ha].
    apply (two_layer Δ HΔ ki ρ (view μ ρ) (cur_get μ) (fun y => AVar y) post Hp).
    - intros y Hy. split; [apply Hi, Hy | exact (view_old_int μ ρ y (AVar y) Hy (Eo y))].
    - intros y Hy. destruct (Ha y Hy) as (w & Ew & El). exists w, y.
      split; [exact Ew | split; [reflexivity | split; [exact El | ]]].
      exact (view_old_arr μ ρ y (AVar y) Hy (Eo y)).
  Qed.

  (** The body of the procedure of a loop: its condition, then the body
      of the loop and the call of the loop, or the end. *)
  Lemma loop_body_sim : forall r lp b inv body Θ l1 l2,
    m = VLoop -> copy_base r = true -> wcond_ok b -> loop_fact (CWhile r lp b inv body) -> wcmd_ok body ->
    (forall p y, In p (known_R Rs lp) -> In y (wmod procs body) -> ~ In y (fnames p)) ->
    Inv 0 [] Θ ->
    (forall ρ, Θ ρ -> Forall (holds ki (view [] ρ)) (known_R Rs lp)) ->
    sim Θ [] (wi [] [] (loop_body Δ Rs (CWhile r lp b inv body))
                (hc_post (loop_contract procs Δ Rs (CWhile r lp b inv body))))
      (WAnd (WImp (wcond_formula b) (wp procs Δ Rs true scope body (WGoal l1 inv)))
            (WImp (FNot (wcond_formula b)) (WGoal l2 (fand inv (FNot (wcond_formula b)))))).
  Proof.
    intros r lp b inv body Θ l1 l2 Hm Hr Hb Hf Hbody HK2 HI HR.
    pose proof Hf as [_ Hsc].
    assert (Etrue : true = inloop m) by (rewrite Hm; reflexivity).
    cbn [loop_body].
    apply (trCond_sim b Hb 0 _ _ [] [] Θ _ HI).
    intros n1 Γ1 Θ1 cnd _ HI1 Hs1 Hc. cbv beta. cbn [windex].
    apply sim_if; [exact Hc | | ].
    - apply (tr_sim true Etrue body Hbody n1 _ _ Γ1 [] _ _ (inv_view n1 [] Θ1 _ HI1)).
      intros n2 Γ2 μ2 Θ2 HI2 Hs2 Hf2. cbv beta.
      apply (sim_loop_tail n2 μ2 Θ2 Γ2 r lp b inv body _ l1 Hm HI2 Hr Hb Hf).
      + rewrite ghost_args_self, Hm. reflexivity.
      + intros ρ Hρ. pose proof (HR ρ (Hs1 ρ (proj1 (Hs2 ρ Hρ)))) as HR0.
        apply Forall_forall. intros p Hp. rewrite Forall_forall in HR0. specialize (HR0 p Hp).
        apply (holds_names ki (view μ2 ρ) (view [] ρ) p); [ | exact HR0].
        intros x Hx. split; [ | split; [reflexivity | ]].
        * apply view_mu_int. intros _. apply Hf2. intros Hin. exact (HK2 p x Hp Hin Hx).
        * apply view_mu_len. intros _. apply Hf2. intros Hin. exact (HK2 p x Hp Hin Hx).
    - apply sim_leaf. intros ρ _. exact (loop_ret_view r lp b inv body [] ρ Hm arrs_nil Hb Hsc).
  Qed.

End Sim.

(** ** The triples

    The simulation with the hypotheses of a triple, for every valuation
    with non-negative array lengths and every interpretation of the
    unknowns: the formula of algorithm 2 is valid under the hypotheses
    exactly when the formula of algorithm 1 is ([wvalid]).  From
    algorithm 2 to algorithm 1 the names of algorithm 2 alone take the
    values the valuation of algorithm 1 already gives them (β is that
    valuation); in the body of a loop [gh.y] takes the value of
    [old.y]. *)

(** [gh.y] with the value of [old.y]. *)
Definition gh_fill (ρ : valuation) : valuation :=
  mkVal (fun x => match classify x with KGh y => vint ρ (old_name y) | _ => vint ρ x end)
        (vbool ρ)
        (fun x => match classify x with KGh y => vlen ρ (old_name y) | _ => vlen ρ x end).

Lemma gh_fill_nonneg : forall ρ, lens_nonneg ρ -> lens_nonneg (gh_fill ρ).
Proof. intros ρ H x. unfold gh_fill. cbn [vlen]. destruct (classify x); apply H. Qed.

Section Triples.
  Variable Δ : senv.
  Hypothesis HΔ : delta_ok Δ = true.
  Variable P : prog.
  Variable Sp : hspec.
  Variable procs : list wproc.
  Variable Rs : rtable.

  Lemma entry_hyps_holds : forall ki ρ, Forall (holds ki ρ) (entry_hyps Δ) <->
    (forall y, assoc y Δ = Some TyInt -> vint ρ y = vint ρ (old_name y)) /\
    (forall y, assoc y Δ = Some TyArr -> vlen ρ y = vlen ρ (old_name y)).
  Proof.
    intros ki ρ. unfold entry_hyps. rewrite Forall_map, Forall_forall. split.
    - intros H. split; intros y Hy; apply assoc_some_In in Hy; exact (H _ Hy).
    - intros [Hi Ha] [y U] Hin. cbn [fst snd]. pose proof (delta_assoc Δ HΔ y U Hin) as Hy.
      destruct (delta_ty Δ HΔ y U Hy) as [-> | ->]; [exact (Hi y Hy) | exact (Ha y Hy)].
  Qed.

  (** A valuation is its own view at the start when the hypotheses
      [old.y = y] of its mode hold. *)
  Lemma view_self : forall m ρ,
    (forall y a, assoc y Δ = Some TyInt -> oimg m y = Some a -> aint ρ a = vint ρ (old_name y)) ->
    (forall y a, assoc y Δ = Some TyArr -> oimg m y = Some a -> alen ρ a = vlen ρ (old_name y)) ->
    veq (view ρ Δ m [] ρ) ρ.
  Proof.
    intros m ρ Hi Ha. apply (view_back ρ Δ HΔ m ρ); [intros; split; reflexivity | reflexivity | exact Hi | exact Ha].
  Qed.

  (** The main triple. *)
  Theorem main_agree : forall scope c pre post,
    wcmd_ok Δ VMain P Sp procs Rs c -> Forall (scoped Δ) pre -> scoped Δ post ->
    wvalid pre (windex P Sp Δ scope [] [] (tr Δ Rs false c 0 (fun _ => ERet AUnit)) post)
    <-> wvalid pre (wp procs Δ Rs true scope c (WGoal (LResult scope) post)).
  Proof.
    intros scope c pre post Hok Hpre Hpost.
    assert (Hsim : forall ki β,
              sim ki β Δ VMain (fun ρ => lens_nonneg ρ /\ Forall (holds ki (view β Δ VMain [] ρ)) pre) []
                (windex P Sp Δ scope [] [] (tr Δ Rs false c 0 (fun _ => ERet AUnit)) post)
                (wp procs Δ Rs true scope c (WGoal (LResult scope) post))).
    { intros ki β.
      apply (triple_sim ki β Δ HΔ VMain P Sp procs Rs scope c post _ 0 [] [] Hok (inv_start ki β Δ HΔ VMain pre)).
      intros μ' ρ Harr. exact (ret_main ki β Δ HΔ VMain post μ' ρ Hpost Harr). }
    assert (Hpre' : forall ki β ρ, Forall (holds ki (view β Δ VMain [] ρ)) pre <-> Forall (holds ki ρ) pre).
    { intros ki β ρ. apply Forall_iff. intros p Hp.
      exact (view_nil_scoped ki β Δ HΔ VMain ρ p (proj1 (Forall_forall _ _) Hpre p Hp)). }
    split; intros H ki ρ Hl Hh; pose proof (Hsim ki ρ) as S0; unfold sim, vall, aall in S0;
      destruct S0 as [S1 S2].
    - assert (V : veq (view ρ Δ VMain [] ρ) ρ).
      { apply view_self; intros y a _ E; cbn [oimg] in E; discriminate E. }
      apply (proj1 (wsem_veq ki _ _ _ V)). apply S1.
      + intros ρ' [Hl' Hh']. apply (H ki ρ' Hl'). apply (Hpre' ki ρ ρ'). exact Hh'.
      + split; [exact Hl | apply (Hpre' ki ρ ρ); exact Hh].
    - apply S2.
      + intros ρ' [Hl' Hh']. apply (H ki (view ρ Δ VMain [] ρ')); [ | exact Hh'].
        apply view_nonneg; assumption.
      + split; [exact Hl | apply (Hpre' ki ρ ρ); exact Hh].
  Qed.

  (** The triple of a procedure: algorithm 1 has the hypotheses
      [x = old.x], algorithm 2 reads [old.x] as the entry name [x]. *)
  Theorem proc_agree : forall scope c pre post,
    wcmd_ok Δ VProc P Sp procs Rs c -> Forall (scoped Δ) pre ->
    scoped ((nu, TyUnit) :: Δ ++ old_ctx Δ) post ->
    wvalid pre (windex P Sp Δ scope [] [] (tr Δ Rs false c 0 (fun _ => ERet AUnit)) post)
    <-> wvalid (pre ++ entry_hyps Δ) (wp procs Δ Rs true scope c (WGoal (LResult scope) post)).
  Proof.
    intros scope c pre post Hok Hpre Hpost.
    assert (Hsim : forall ki β,
              sim ki β Δ VProc (fun ρ => lens_nonneg ρ /\ Forall (holds ki (view β Δ VProc [] ρ)) pre) []
                (windex P Sp Δ scope [] [] (tr Δ Rs false c 0 (fun _ => ERet AUnit)) post)
                (wp procs Δ Rs true scope c (WGoal (LResult scope) post))).
    { intros ki β.
      apply (triple_sim ki β Δ HΔ VProc P Sp procs Rs scope c post _ 0 [] [] Hok (inv_start ki β Δ HΔ VProc pre)).
      intros μ' ρ Harr. exact (ret_proc ki β Δ HΔ VProc post μ' ρ eq_refl Hpost Harr). }
    assert (Hpre' : forall ki β ρ, Forall (holds ki (view β Δ VProc [] ρ)) pre <-> Forall (holds ki ρ) pre).
    { intros ki β ρ. apply Forall_iff. intros p Hp.
      exact (view_nil_scoped ki β Δ HΔ VProc ρ p (proj1 (Forall_forall _ _) Hpre p Hp)). }
    split; intros H ki ρ Hl Hh; pose proof (Hsim ki ρ) as S0; unfold sim, vall, aall in S0;
      destruct S0 as [S1 S2].
    - apply Forall_app in Hh as [Hh He]. apply entry_hyps_holds in He as [Hei Hea].
      assert (V : veq (view ρ Δ VProc [] ρ) ρ).
      { apply view_self; intros y a Hy E; cbn [oimg] in E; injection E as <-; [exact (Hei y Hy) | exact (Hea y Hy)]. }
      apply (proj1 (wsem_veq ki _ _ _ V)). apply S1.
      + intros ρ' [Hl' Hh']. apply (H ki ρ' Hl'). apply (Hpre' ki ρ ρ'). exact Hh'.
      + split; [exact Hl | apply (Hpre' ki ρ ρ); exact Hh].
    - apply S2.
      + intros ρ' [Hl' Hh']. apply (H ki (view ρ Δ VProc [] ρ')); [apply view_nonneg; assumption | ].
        apply Forall_app. split; [exact Hh' | ]. apply entry_hyps_holds. split; intros y Hy.
        * rewrite (view_int ρ Δ VProc [] ρ' y Hy), (view_old_int ρ Δ HΔ VProc [] ρ' y (AVar y) Hy eq_refl).
          reflexivity.
        * rewrite (view_arr ρ Δ VProc [] ρ' y Hy), (view_old_arr ρ Δ HΔ VProc [] ρ' y (AVar y) Hy eq_refl).
          reflexivity.
      + split; [exact Hl | apply (Hpre' ki ρ ρ); exact Hh].
  Qed.

  (** The body of a loop: algorithm 2 checks the body of its procedure
      under I ∧ R with [gh.y] for [old.y], algorithm 1 the body of the
      loop under I ∧ R ∧ b. *)
  Theorem loop_agree : forall r lp b inv body,
    copy_base r = true -> wcond_ok Δ b ->
    loop_fact Δ VLoop P Sp procs Rs (CWhile r lp b inv body) -> wcmd_ok Δ VLoop P Sp procs Rs body ->
    (forall p y, In p (known_R Rs lp) -> In y (wmod procs body) -> ~ In y (fnames p)) ->
    wvalid (hc_pre (loop_contract procs Δ Rs (CWhile r lp b inv body)))
      (windex P Sp Δ lp [] [] (loop_body Δ Rs (CWhile r lp b inv body))
         (hc_post (loop_contract procs Δ Rs (CWhile r lp b inv body))))
    <-> wvalid (inv :: known_R Rs lp ++ [wcond_formula b])
          (wp procs Δ Rs true lp body (WGoal (LResult lp) inv)).
  Proof.
    intros r lp b inv body Hr Hb Hf Hbody HK2. pose proof Hf as [_ Hsc].
    set (c := CWhile r lp b inv body) in *.
    set (w1 := WAnd (WImp (wcond_formula b) (wp procs Δ Rs true lp body (WGoal (LResult lp) inv)))
                    (WImp (FNot (wcond_formula b))
                       (WGoal (LResult lp) (fand inv (FNot (wcond_formula b)))))).
    assert (Hsim : forall ki β,
              sim ki β Δ VLoop
                (fun ρ => lens_nonneg ρ /\ Forall (holds ki (view β Δ VLoop [] ρ)) (inv :: known_R Rs lp)) []
                (windex P Sp Δ lp [] [] (loop_body Δ Rs c) (hc_post (loop_contract procs Δ Rs c))) w1).
    { intros ki β.
      apply (loop_body_sim ki β Δ HΔ VLoop P Sp procs Rs lp r lp b inv body _ (LResult lp) (LResult lp)
               eq_refl Hr Hb Hf Hbody HK2 (inv_start ki β Δ HΔ VLoop (inv :: known_R Rs lp))).
      intros ρ [_ Hh]. exact (Forall_inv_tail Hh). }
    assert (Hhyp : forall ki β ρ,
              Forall (holds ki ρ) (hc_pre (loop_contract procs Δ Rs c))
              <-> Forall (holds ki (view β Δ VLoop [] ρ)) (inv :: known_R Rs lp)).
    { intros ki β ρ. unfold c. cbn [loop_contract hc_pre]. rewrite Forall_map. apply Forall_iff.
      intros p Hp. cbv beta.
      apply (loop_hyp_view ki β Δ HΔ VLoop Rs (CWhile r lp b inv body) ρ p eq_refl).
      - exact (proj1 (Forall_forall _ _) Hsc p Hp).
      - intros y Hy. apply (uses_old_in _ p y); [ | exact Hy]. cbn [loop_facts].
        destruct Hp as [<- | Hp]; [now left | right; apply in_or_app; now left]. }
    split; intros H ki ρ Hl Hh.
    - pose proof (Hsim ki ρ) as S0. unfold sim, vall, aall in S0. destruct S0 as [S1 _].
      apply Forall_cons_iff in Hh as [Hinv Hh]. apply Forall_app in Hh as [HR Hbf].
      assert (V : veq (view ρ Δ VLoop [] (gh_fill ρ)) ρ).
      { apply (view_back ρ Δ HΔ VLoop (gh_fill ρ)).
        - intros x Hx. unfold gh_fill. cbn [vint vlen].
          destruct (classify x) eqn:E; try (split; reflexivity).
          first [elim (Hx _ E) | elim (Hx _ eq_refl)].
        - reflexivity.
        - intros y a Hy E. cbn [oimg] in E. injection E as <-. unfold aint, gh_fill. cbn [aterm teval vint].
          rewrite (classify_gh y (proj2 (delta_var Δ HΔ y _ Hy))). reflexivity.
        - intros y a Hy E. cbn [oimg] in E. injection E as <-. unfold gh_fill. cbn [alen vlen].
          rewrite (classify_gh y (proj2 (delta_var Δ HΔ y _ Hy))). reflexivity. }
      assert (G : wsem ki (view ρ Δ VLoop [] (gh_fill ρ)) w1).
      { apply S1.
        - intros ρ' [Hl' Hh']. apply (H ki ρ' Hl'). apply (Hhyp ki ρ ρ'). exact Hh'.
        - split; [apply gh_fill_nonneg, Hl | ].
          apply (Forall_impl _ (fun p Hp => proj2 (holds_veq ki _ _ p V) Hp)).
          constructor; assumption. }
      apply (proj1 (wsem_veq ki _ _ _ V)) in G. unfold w1 in G. cbn [wsem] in G. destruct G as [G _].
      apply G. exact (Forall_inv Hbf).
    - pose proof (Hsim ki ρ) as S0. unfold sim, vall, aall in S0. destruct S0 as [_ S2].
      apply S2.
      + intros ρ' [Hl' Hh']. unfold w1. cbn [wsem]. split.
        * intros Hbf. apply (H ki (view ρ Δ VLoop [] ρ')); [apply view_nonneg; assumption | ].
          apply Forall_cons_iff in Hh' as [Hinv HR]. constructor; [exact Hinv | ].
          apply Forall_app. split; [exact HR | constructor; [exact Hbf | constructor]].
        * intros Hnb. apply holds_fand_not. split; [exact (Forall_inv Hh') | exact Hnb].
      + split; [exact Hl | apply (Hhyp ki ρ ρ); exact Hh].
  Qed.
End Triples.
