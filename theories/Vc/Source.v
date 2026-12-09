(** * What an admissible program gives the simulation

    The simulation of Vc/Sim.v asks of a command the types of its
    variables, the forms of the names it binds and the procedures of its
    calls and loops in the translation ([wcmd_ok], [loop_fact] of
    Vc/SimCond.v).  Here they follow from the admissibility of a
    numbered program ([source_ok] of Vc/Check.v):

    - [number] of While/Number.v binds every read to a name [rd.N]
      ([std_cmd], [number_std]);
    - the checker of the translation in translation mode reads the types
      of the source back through the continuations of the translation
      ([trTerm_ty], [tr_good]): a term of a command is over integer
      variables and lengths of arrays, an assignment to an array copies
      an array.  This is [cgood]: the rules [cmd_ok] of Vc/SimCond.v,
      read through the bodies of the loops; with the procedures of the
      loops it gives [wcmd_ok] of every triple ([cgood_ok],
      [cgood_loops]);
    - the facts of the pass Known are over the scope of their triple,
      and the stable context of a loop mentions no variable its body
      modifies ([known_facts]);
    - the loops of a command, nested ones included, are a list
      ([loops]); the procedures of the loops and the obligations of
      their bodies follow it ([tr_loops_map], [loop_obligations_map]). *)

From Stdlib Require Import String List Bool ZArith Lia.
Import ListNotations.
From Liquid.Common Require Import Result Assoc.
From Liquid.Logic Require Import Formula Subst Obligation.
From Liquid.Lang Require Import Typing(tenv, atom_ty, atoms_ty, args_ok, cond_ok, args_ok_atoms_ty, nu,
  distinct, distinct_NoDup, ty_eqb_eq).
From Liquid.Refine Require Import Env(fnames, scoped, scoped_fv, scoped_intro, scoped_mono, names_of_iff,
  names_len_iff).
From Liquid.Refine Require Import Spec(extend, scope_of, len_ty, names_of, names_len).
From Liquid.Refine Require Import Wp(wpf(..), flatten).
From Hoare.Lang Require Import Names Syntax Store Typing.
From Hoare.HoareTy Require Import Spec Gen.
From Hoare.While Require Import Syntax Mod Known Number Translate.
From Hoare.Vc Require Import Wp Check SimCond.

Local Open Scope list_scope.

(** ** The loops of a command *)

Fixpoint loops (c : cmd) : list cmd :=
  match c with
  | CWhile _ _ _ _ body => c :: loops body
  | CSeq c1 c2 | CIf _ c1 c2 => loops c1 ++ loops c2
  | CSkip | CAssign _ _ | CSet _ _ _ | CPop _ | CCall _ _ => []
  end.

Definition is_loop (c : cmd) : Prop := match c with CWhile _ _ _ _ _ => True | _ => False end.

Lemma loops_are_loops : forall c c', In c' (loops c) -> is_loop c'.
Proof.
  induction c as [ | x t | a i t | a | c1 IH1 c2 IH2 | b c1 IH1 c2 IH2 | r lp b inv body IH | r p];
    intros c' H; cbn [loops] in H; try contradiction.
  - apply in_app_or in H as [H | H]; auto.
  - apply in_app_or in H as [H | H]; auto.
  - destruct H as [<- | H]; [exact I | auto].
Qed.

(** The loops of the body of a loop of [c] are loops of [c]. *)
Lemma loops_sub : forall c r lp b inv body,
  In (CWhile r lp b inv body) (loops c) -> incl (loops body) (loops c).
Proof.
  induction c as [ | x t | a i t | a | c1 IH1 c2 IH2 | b c1 IH1 c2 IH2 | r lp b inv body IH | r p];
    intros r0 lp0 b0 inv0 body0 H; cbn [loops] in H |- *; try contradiction.
  - apply in_app_or in H as [H | H]; [apply incl_appl, (IH1 _ _ _ _ _ H) | apply incl_appr, (IH2 _ _ _ _ _ H)].
  - apply in_app_or in H as [H | H]; [apply incl_appl, (IH1 _ _ _ _ _ H) | apply incl_appr, (IH2 _ _ _ _ _ H)].
  - destruct H as [E | H]; [injection E as _ _ _ _ <-; apply incl_tl, incl_refl | ].
    apply incl_tl, (IH _ _ _ _ _ H).
Qed.

Lemma loops_inv : forall c r lp b inv body, In (CWhile r lp b inv body) (loops c) -> In inv (invs c).
Proof.
  induction c as [ | x t | a i t | a | c1 IH1 c2 IH2 | b c1 IH1 c2 IH2 | r lp b inv body IH | r p];
    intros r0 lp0 b0 inv0 body0 H; cbn [loops invs] in H |- *; try contradiction.
  - apply in_app_or in H as [H | H]; apply in_or_app; [left | right]; eauto.
  - apply in_app_or in H as [H | H]; apply in_or_app; [left | right]; eauto.
  - destruct H as [E | H]; [injection E as _ _ _ <- _; now left | right; eauto].
Qed.

(** The name of the procedure of a loop. *)
Definition loop_lp (c : cmd) : string := match c with CWhile _ lp _ _ _ => lp | _ => EmptyString end.

(** The procedure of a loop and its contract.  It is read only at the
    elements of [loops], which are loops ([loops_are_loops]). *)
Definition loop_entry (procs : list wproc) (Δ : senv) (Rs : rtable) (c : cmd)
  : fundef * (string * hcontract) :=
  match c with
  | CWhile r lp b inv body =>
      (mkFun lp [] TyUnit (loop_body Δ Rs r lp b inv body), (lp, loop_contract procs Δ Rs r lp b inv body))
  | _ => (mkFun EmptyString [] TyUnit (ERet AUnit), (EmptyString, default_hc))
  end.

Lemma tr_loops_map : forall procs Δ Rs c,
  tr_loops procs Δ Rs c = map (loop_entry procs Δ Rs) (loops c).
Proof.
  intros procs Δ Rs.
  induction c as [ | x t | a i t | a | c1 IH1 c2 IH2 | b c1 IH1 c2 IH2 | r lp b inv body IH | r p];
    cbn [tr_loops loops map]; try reflexivity.
  - now rewrite map_app, IH1, IH2.
  - now rewrite map_app, IH1, IH2.
  - now rewrite IH.
Qed.

(** The procedures of the loops of [c] are named by [loop_lp]. *)
Lemma loop_entry_names : forall procs Δ Rs c,
  map (fun c' => fd_name (fst (loop_entry procs Δ Rs c'))) (loops c) = map loop_lp (loops c).
Proof.
  intros procs Δ Rs c. apply map_ext_in. intros c' Hc. pose proof (loops_are_loops c c' Hc) as Hl.
  destruct c'; try (exfalso; exact Hl). reflexivity.
Qed.

(** The obligations of the body of a loop in algorithm 1. *)
Definition loop_ob (procs : list wproc) (Δ : senv) (Rs : rtable) (with_R : bool) (c : cmd) : list obligation :=
  match c with
  | CWhile _ lp b inv body =>
      flatten (body_hyps Rs lp inv b) (wp procs Δ Rs with_R lp body (WGoal (LResult lp) inv))
  | _ => []
  end.

Lemma loop_obligations_map : forall procs Δ Rs with_R c,
  loop_obligations procs Δ Rs with_R c = flat_map (loop_ob procs Δ Rs with_R) (loops c).
Proof.
  intros procs Δ Rs with_R.
  induction c as [ | x t | a i t | a | c1 IH1 c2 IH2 | b c1 IH1 c2 IH2 | r lp b inv body IH | r p];
    cbn [loop_obligations loops flat_map]; try reflexivity.
  - now rewrite flat_map_app, IH1, IH2.
  - now rewrite flat_map_app, IH1, IH2.
  - now rewrite IH.
Qed.

(** ** The names of [number] *)

Fixpoint std_term (t : wterm) : Prop :=
  match t with
  | WVar _ | WNum _ | WLen _ => True
  | WAdd t1 t2 | WSub t1 t2 => std_term t1 /\ std_term t2
  | WGet r _ i => (exists N, r = rd_name N) /\ std_term i
  end.

Definition std_cond (b : wcond) : Prop :=
  match b with WLt t1 t2 | WLe t1 t2 | WEq t1 t2 => std_term t1 /\ std_term t2 end.

Fixpoint std_cmd (c : cmd) : Prop :=
  match c with
  | CSkip | CPop _ | CCall _ _ => True
  | CAssign _ t => std_term t
  | CSet _ i t => std_term i /\ std_term t
  | CSeq c1 c2 => std_cmd c1 /\ std_cmd c2
  | CIf b c1 c2 => std_cond b /\ std_cmd c1 /\ std_cmd c2
  | CWhile _ _ b _ body => std_cond b /\ std_cmd body
  end.

Lemma num_term_std : forall t n, std_term (fst (num_term t n)).
Proof.
  induction t as [x | z | t1 IH1 t2 IH2 | t1 IH1 t2 IH2 | a | r a i IH]; intros n; cbn [num_term];
    try exact I.
  - specialize (IH1 n). destruct (num_term t1 n) as [t1' n1]. specialize (IH2 n1).
    destruct (num_term t2 n1) as [t2' n2]. cbn [fst std_term] in *. auto.
  - specialize (IH1 n). destruct (num_term t1 n) as [t1' n1]. specialize (IH2 n1).
    destruct (num_term t2 n1) as [t2' n2]. cbn [fst std_term] in *. auto.
  - specialize (IH n). destruct (num_term i n) as [i' n1]. cbn [fst std_term] in *. eauto.
Qed.

Lemma num_cond_std : forall b n, std_cond (fst (num_cond b n)).
Proof.
  intros [t1 t2 | t1 t2 | t1 t2] n; cbn [num_cond];
    pose proof (num_term_std t1 n) as H1; destruct (num_term t1 n) as [t1' n1];
    pose proof (num_term_std t2 n1) as H2; destruct (num_term t2 n1) as [t2' n2];
    cbn [fst std_cond] in *; auto.
Qed.

Lemma num_cmd_std : forall c k, std_cmd (fst (num_cmd c k)).
Proof.
  induction c as [ | x t | a i t | a | c1 IH1 c2 IH2 | b c1 IH1 c2 IH2 | r lp b inv body IH | r p];
    intros k; cbn [num_cmd]; try exact I.
  - pose proof (num_term_std t (n_rd k)) as H. destruct (num_term t (n_rd k)) as [t' n]. exact H.
  - pose proof (num_term_std i (n_rd k)) as H1. destruct (num_term i (n_rd k)) as [i' n1].
    pose proof (num_term_std t n1) as H2. destruct (num_term t n1) as [t' n2]. cbn [fst std_cmd] in *. auto.
  - specialize (IH1 k). destruct (num_cmd c1 k) as [c1' k1]. specialize (IH2 k1).
    destruct (num_cmd c2 k1) as [c2' k2]. cbn [fst std_cmd] in *. auto.
  - pose proof (num_cond_std b (n_rd k)) as Hb. destruct (num_cond b (n_rd k)) as [b' n].
    specialize (IH1 (with_rd k n)). destruct (num_cmd c1 (with_rd k n)) as [c1' k1]. specialize (IH2 k1).
    destruct (num_cmd c2 k1) as [c2' k2]. cbn [fst std_cmd] in *. auto.
  - pose proof (num_cond_std b (n_rd k)) as Hb. destruct (num_cond b (n_rd k)) as [b' n].
    specialize (IH (mkCnt n (S (n_cl k)) (S (n_loop k)))).
    destruct (num_cmd body (mkCnt n (S (n_cl k)) (S (n_loop k)))) as [body' k1]. cbn [fst std_cmd] in *. auto.
Qed.

Lemma num_procs_std : forall procs k, Forall (fun pr => std_cmd (pr_body pr)) (fst (num_procs procs k)).
Proof.
  induction procs as [|pr procs IH]; intros k; cbn [num_procs]; [constructor | ].
  unfold num_proc. pose proof (num_cmd_std (pr_body pr) k) as H.
  destruct (num_cmd (pr_body pr) k) as [body k1]. specialize (IH k1).
  destruct (num_procs procs k1) as [procs' k2]. cbn [fst] in *. constructor; [exact H | exact IH].
Qed.

Theorem number_std : forall W0,
  Forall (fun pr => std_cmd (pr_body pr)) (w_procs (number W0)) /\ std_cmd (w_main (number W0)).
Proof.
  intros W0. unfold number. pose proof (num_procs_std (w_procs W0) (mkCnt 0 0 0)) as H.
  destruct (num_procs (w_procs W0) (mkCnt 0 0 0)) as [procs k].
  pose proof (num_cmd_std (w_main W0) k) as Hm. destruct (num_cmd (w_main W0) k) as [main k'].
  cbn [w_procs w_main fst] in *. auto.
Qed.

(** ** The types of the source, read back from the translation *)

(** A context that grows ([extends] of Lang/Store.v) keeps the types of
    the atoms. *)
Lemma atom_ty_ext : forall (Γ Γ' : tenv) a T, extends Γ Γ' -> atom_ty Γ a = Some T -> atom_ty Γ' a = Some T.
Proof. intros Γ Γ' [x | z | b | ] T H Ha; cbn [atom_ty] in *; [exact (H x T Ha) | exact Ha ..]. Qed.

Section Types.
  Variable P : prog.
  Variable Sp : hspec.
  Variable Δ : senv.
  Hypothesis HΔ : delta_ok Δ = true.

  (** The type of the atom of a term: a variable has its own, anything
      else is an integer over integer variables and lengths. *)
  Definition wshape (t : wterm) (U : ty) : Prop :=
    match t with
    | WVar x => assoc x Δ = Some U
    | _ => U = TyInt /\ wterm_ok Δ t
    end.

  Lemma wshape_int : forall t, wshape t TyInt -> wterm_ok Δ t.
  Proof. intros t H. destruct t; [exact H | exact (proj2 H) ..]. Qed.

  Lemma wshape_arr : forall t, wshape t TyArr -> exists b, t = WVar b /\ assoc b Δ = Some TyArr.
  Proof. intros t H. destruct t; [eauto | destruct H as [H _]; discriminate H ..]. Qed.

  Lemma trTerm_ty : forall ip G t, std_term t -> forall n k Γ T,
    ty_expr MTrans P Sp Δ ip G Γ (trTerm t n k) = Ok T ->
    exists n' Γ' a U, ty_expr MTrans P Sp Δ ip G Γ' (k a n') = Ok T /\ extends Γ Γ' /\
      atom_ty Γ' a = Some U /\ wshape t U.
  Proof.
    intros ip G. induction t as [x | z | t1 IH1 t2 IH2 | t1 IH1 t2 IH2 | a | r a i IH];
      intros Hstd n k Γ T H; cbn [trTerm std_term] in H, Hstd.
    - cbn [ty_expr] in H. destruct (assoc x Δ) as [U | ] eqn:Ex; [ | discriminate H].
      bind_in H u Hf. apply require_ok, fresh_ok_inv in Hf as (_ & Hg & _).
      exists (S n), ((tmp_name n, U) :: Γ), (AVar (tmp_name n)), U.
      split; [exact H | split; [apply extends_cons, Hg | split; [cbn [atom_ty]; apply assoc_cons_eq | exact Ex]]].
    - exists n, Γ, (ANum z), TyInt.
      split; [exact H | split; [apply extends_refl | split; [reflexivity | split; [reflexivity | exact I]]]].
    - destruct Hstd as [Hs1 Hs2].
      destruct (IH1 Hs1 n _ Γ T H) as (n1 & Γ1 & a1 & U1 & H1 & E1 & A1 & W1).
      destruct (IH2 Hs2 n1 _ Γ1 T H1) as (n2 & Γ2 & a2 & U2 & H2 & E2 & A2 & W2).
      cbn [ty_expr] in H2. bind_in H2 u Ha. bind_in H2 u' Hf.
      apply require_ok in Ha, Hf. apply fresh_ok_inv in Hf as (_ & Hg & _).
      apply args_ok_atoms_ty in Ha. cbn [atoms_ty fst prim_sig] in Ha.
      rewrite (atom_ty_ext _ _ a1 U1 E2 A1), A2 in Ha. cbn in Ha. injection Ha as -> ->.
      exists (S n2), ((tmp_name n2, TyInt) :: Γ2), (AVar (tmp_name n2)), TyInt.
      split; [exact H2 | split; [ | split; [cbn [atom_ty]; apply assoc_cons_eq | ]]].
      + exact (extends_trans _ _ _ E1 (extends_trans _ _ _ E2 (extends_cons Γ2 _ TyInt Hg))).
      + split; [reflexivity | split; [apply wshape_int, W1 | apply wshape_int, W2]].
    - destruct Hstd as [Hs1 Hs2].
      destruct (IH1 Hs1 n _ Γ T H) as (n1 & Γ1 & a1 & U1 & H1 & E1 & A1 & W1).
      destruct (IH2 Hs2 n1 _ Γ1 T H1) as (n2 & Γ2 & a2 & U2 & H2 & E2 & A2 & W2).
      cbn [ty_expr] in H2. bind_in H2 u Ha. bind_in H2 u' Hf.
      apply require_ok in Ha, Hf. apply fresh_ok_inv in Hf as (_ & Hg & _).
      apply args_ok_atoms_ty in Ha. cbn [atoms_ty fst prim_sig] in Ha.
      rewrite (atom_ty_ext _ _ a1 U1 E2 A1), A2 in Ha. cbn in Ha. injection Ha as -> ->.
      exists (S n2), ((tmp_name n2, TyInt) :: Γ2), (AVar (tmp_name n2)), TyInt.
      split; [exact H2 | split; [ | split; [cbn [atom_ty]; apply assoc_cons_eq | ]]].
      + exact (extends_trans _ _ _ E1 (extends_trans _ _ _ E2 (extends_cons Γ2 _ TyInt Hg))).
      + split; [reflexivity | split; [apply wshape_int, W1 | apply wshape_int, W2]].
    - cbn [ty_expr] in H. destruct (assoc a Δ) as [Ua | ] eqn:Ea; [ | discriminate H].
      bind_in H u Hf. bind_in H u1 Ha. bind_in H u2 Hf2.
      apply require_ok in Hf, Ha, Hf2. apply fresh_ok_inv in Hf as (_ & Hg & _).
      apply fresh_ok_inv in Hf2 as (_ & Hg2 & _).
      apply args_ok_atoms_ty in Ha. cbn [atoms_ty atom_ty fst prim_sig] in Ha.
      rewrite assoc_cons_eq in Ha. cbn in Ha. injection Ha as ->.
      exists (S (S n)), ((tmp_name (S n), TyInt) :: (tmp_name n, TyArr) :: Γ), (AVar (tmp_name (S n))), TyInt.
      split; [exact H | split; [ | split; [cbn [atom_ty]; apply assoc_cons_eq | ]]].
      + exact (extends_trans _ _ _ (extends_cons Γ _ TyArr Hg) (extends_cons _ _ TyInt Hg2)).
      + split; [reflexivity | exact Ea].
    - destruct Hstd as [(N & ->) Hsi].
      destruct (IH Hsi n _ Γ T H) as (n1 & Γ1 & ai & Ui & H1 & E1 & A1 & W1).
      cbn [ty_expr] in H1. destruct (assoc a Δ) as [Ua | ] eqn:Ea; [ | discriminate H1].
      bind_in H1 u Hf. bind_in H1 u1 Ha. bind_in H1 u2 Hf2.
      apply require_ok in Hf, Ha, Hf2. apply fresh_ok_inv in Hf as (_ & Hg & _).
      apply fresh_ok_inv in Hf2 as (_ & Hg2 & _).
      apply args_ok_atoms_ty in Ha. cbn [atoms_ty atom_ty fst prim_sig] in Ha.
      rewrite assoc_cons_eq, (atom_ty_ext _ _ ai Ui (extends_cons Γ1 (tmp_name n1) Ua Hg) A1) in Ha. cbn in Ha.
      injection Ha as -> ->.
      exists (S n1), ((rd_name N, TyInt) :: (tmp_name n1, TyArr) :: Γ1), (AVar (rd_name N)), TyInt.
      split; [exact H1 | split; [ | split; [cbn [atom_ty]; apply assoc_cons_eq | ]]].
      + exact (extends_trans _ _ _ E1 (extends_trans _ _ _ (extends_cons Γ1 _ TyArr Hg) (extends_cons _ _ TyInt Hg2))).
      + split; [reflexivity | split; [eauto | split; [exact Ea | apply wshape_int, W1]]].
  Qed.

  Lemma two_ty : forall ip G t1 t2, std_term t1 -> std_term t2 ->
    forall n (k : atom -> atom -> nat -> expr) Γ T,
    ty_expr MTrans P Sp Δ ip G Γ (trTerm t1 n (fun a1 n1 => trTerm t2 n1 (fun a2 n2 => k a1 a2 n2))) = Ok T ->
    exists n' Γ' a1 a2 U1 U2, ty_expr MTrans P Sp Δ ip G Γ' (k a1 a2 n') = Ok T /\
      atom_ty Γ' a1 = Some U1 /\ atom_ty Γ' a2 = Some U2 /\ wshape t1 U1 /\ wshape t2 U2.
  Proof.
    intros ip G t1 t2 Hs1 Hs2 n k Γ T H.
    destruct (trTerm_ty ip G t1 Hs1 n _ Γ T H) as (n1 & Γ1 & a1 & U1 & H1 & E1 & A1 & W1).
    destruct (trTerm_ty ip G t2 Hs2 n1 _ Γ1 T H1) as (n2 & Γ2 & a2 & U2 & H2 & E2 & A2 & W2).
    exists n2, Γ2, a1, a2, U1, U2. split; [exact H2 | split; [exact (atom_ty_ext _ _ a1 U1 E2 A1) | auto]].
  Qed.

  (** A condition followed by its branch. *)
  Lemma trCond_if_ty : forall ip G b, std_cond b -> cond_pure b = true ->
    forall n (e1 e2 : nat -> expr) Γ T,
    ty_expr MTrans P Sp Δ ip G Γ (trCond b n (fun cnd n1 => EIf cnd (e1 n1) (e2 n1))) = Ok T ->
    wcond_ok Δ b /\
    exists n1 Γ1 T2, ty_expr MTrans P Sp Δ ip G Γ1 (e1 n1) = Ok T /\
                     ty_expr MTrans P Sp Δ ip G Γ1 (e2 n1) = Ok T2.
  Proof.
    intros ip G b Hstd Hp n e1 e2 Γ T H.
    assert (Hgen : forall c t1 t2, std_term t1 -> std_term t2 ->
              ty_expr MTrans P Sp Δ ip G Γ
                (trTerm t1 n (fun a1 n1 => trTerm t2 n1 (fun a2 n2 => EIf (CCmp c a1 a2) (e1 n2) (e2 n2)))) = Ok T ->
              (wterm_ok Δ t1 /\ wterm_ok Δ t2) /\
              exists n1 Γ1 T2, ty_expr MTrans P Sp Δ ip G Γ1 (e1 n1) = Ok T /\
                               ty_expr MTrans P Sp Δ ip G Γ1 (e2 n1) = Ok T2).
    { intros c t1 t2 Hs1 Hs2 Ht.
      destruct (two_ty ip G t1 t2 Hs1 Hs2 n (fun a1 a2 n2 => EIf (CCmp c a1 a2) (e1 n2) (e2 n2)) Γ T Ht)
        as (n' & Γ' & a1 & a2 & U1 & U2 & Hk & A1 & A2 & W1 & W2).
      cbn [ty_expr] in Hk. bind_in Hk u Hc. apply require_ok in Hc. cbn [cond_ok] in Hc.
      apply args_ok_atoms_ty in Hc. cbn [atoms_ty] in Hc. rewrite A1, A2 in Hc. cbn in Hc.
      injection Hc as -> ->.
      bind_in Hk T1 He1. bind_in Hk T2 He2. bind_in Hk u2 Heq. injection Hk as <-.
      split; [split; [apply wshape_int, W1 | apply wshape_int, W2] | ]. exists n', Γ', T2. auto. }
    destruct b as [t1 t2 | t1 t2 | t1 t2]; destruct Hstd as [Hs1 Hs2]; cbv beta iota zeta delta [trCond] in H;
      destruct (Hgen _ t1 t2 Hs1 Hs2 H) as [Hok Hex]; (split; [split; [exact Hp | exact Hok] | exact Hex]).
  Qed.

  (** *** Commands *)

  Variable procs : list wproc.
  Variable Rs : rtable.

  (** The body of the procedure of a loop is typed. *)
  Definition loop_typed (c : cmd) : Prop :=
    match c with
    | CWhile r lp b inv body => exists G T, ty_expr MTrans P Sp Δ true G [] (loop_body Δ Rs r lp b inv body) = Ok T
    | _ => True
    end.

  (** What the simulation needs of a command and of the bodies of its
      loops, but for the procedures of the loops: the rules [cmd_ok] of
      Vc/SimCond.v, read at a loop as the rules of its body.  [wcmd_ok]
      reads the same rules the other way: it stops at a loop and asks
      [loop_fact] of it. *)
  Definition cgood (c : cmd) : Prop := cmd_ok Δ P Sp procs (fun _ body_ok => body_ok) c.

  Hypothesis Hprocs : forall p, In p (map pr_name procs) ->
    exists pr, find_proc p procs = Some pr /\ proc_fact Δ P Sp p pr.

  Lemma tr_good : forall c, std_cmd c -> conds_pure c = true -> undeclared (map pr_name procs) c = [] ->
    (forall c', In c' (loops c) -> loop_typed c') ->
    forall il ip G n k Γ T, ty_expr MTrans P Sp Δ ip G Γ (tr Δ Rs il c n k) = Ok T ->
    (exists n' Γ', ty_expr MTrans P Sp Δ ip G Γ' (k n') = Ok T) /\ cgood c.
  Proof.
    induction c as [ | x t | a i t | a | c1 IH1 c2 IH2 | b c1 IH1 c2 IH2 | r lp b inv body IH | r p];
      intros Hstd Hpure Hund Hloops il ip G n k Γ T H;
      cbn [std_cmd conds_pure undeclared loops tr] in Hstd, Hpure, Hund, Hloops, H; cbn [cgood cmd_ok].
    - split; [eauto | exact I].
    - destruct (trTerm_ty ip G t Hstd n _ Γ T H) as (n1 & Γ1 & a & U & H1 & _ & A & W).
      cbn [ty_expr] in H1. destruct (assoc x Δ) as [Tx | ] eqn:Ex; [ | discriminate H1].
      bind_in H1 u Ha. apply require_ok, args_ok_atoms_ty in Ha. cbn [atoms_ty] in Ha.
      rewrite A in Ha. cbn in Ha. injection Ha as ->.
      split; [eauto | ]. destruct (delta_ty Δ HΔ x Tx Ex) as [-> | ->].
      + left. split; [reflexivity | apply wshape_int, W].
      + right. split; [reflexivity | apply wshape_arr, W].
    - destruct Hstd as [Hsi Hst].
      destruct (two_ty ip G i t Hsi Hst n
                  (fun ai av n2 => ERead (tmp_name n2) a
                     (EPrim (tmp_name (S n2)) PSet [AVar (tmp_name n2); ai; av]
                        (EWrite a (AVar (tmp_name (S n2))) (k (S (S n2)))))) Γ T H)
        as (n2 & Γ2 & ai & av & Ui & Uv & Hk & Ai & Av & Wi & Wv).
      cbn [ty_expr] in Hk. destruct (assoc a Δ) as [Ua | ] eqn:Ea; [ | discriminate Hk].
      bind_in Hk u Hf. bind_in Hk u1 Ha. bind_in Hk u2 Hf2. bind_in Hk u3 Hw.
      apply require_ok in Hf, Ha. apply fresh_ok_inv in Hf as (_ & Hg & _).
      apply args_ok_atoms_ty in Ha. cbn [atoms_ty atom_ty fst prim_sig] in Ha.
      rewrite assoc_cons_eq, (atom_ty_ext _ _ ai Ui (extends_cons Γ2 (tmp_name n2) Ua Hg) Ai),
        (atom_ty_ext _ _ av Uv (extends_cons Γ2 (tmp_name n2) Ua Hg) Av) in Ha. cbn in Ha. injection Ha as -> -> ->.
      split; [eauto | ]. split; [reflexivity | split; [apply wshape_int, Wi | apply wshape_int, Wv]].
    - cbn [ty_expr] in H. destruct (assoc a Δ) as [Ua | ] eqn:Ea; [ | discriminate H].
      bind_in H u Hf. bind_in H u1 Ha. bind_in H u2 Hf2. bind_in H u3 Hw.
      apply require_ok, args_ok_atoms_ty in Ha. cbn [atoms_ty atom_ty fst prim_sig] in Ha.
      rewrite assoc_cons_eq in Ha. cbn in Ha. injection Ha as ->.
      split; [eauto | reflexivity].
    - destruct Hstd as [Hs1 Hs2]. apply andb_prop in Hpure as [Hp1 Hp2].
      apply app_eq_nil in Hund as [Hu1 Hu2].
      destruct (IH1 Hs1 Hp1 Hu1 (fun c' Hc => Hloops c' (in_or_app _ _ _ (or_introl Hc)))
                  il ip G n _ Γ T H) as [(n1 & Γ1 & H1) G1].
      destruct (IH2 Hs2 Hp2 Hu2 (fun c' Hc => Hloops c' (in_or_app _ _ _ (or_intror Hc)))
                  il ip G n1 k Γ1 T H1) as [Hex G2].
      split; [exact Hex | split; assumption].
    - destruct Hstd as (Hsb & Hs1 & Hs2). apply andb_prop in Hpure as [Hpure Hp2].
      apply andb_prop in Hpure as [Hpb Hp1]. apply app_eq_nil in Hund as [Hu1 Hu2].
      destruct (trCond_if_ty ip G b Hsb Hpb n (fun n1 => tr Δ Rs il c1 n1 k) (fun n1 => tr Δ Rs il c2 n1 k) Γ T H)
        as [Hb (n1 & Γ1 & T2 & He1 & He2)].
      destruct (IH1 Hs1 Hp1 Hu1 (fun c' Hc => Hloops c' (in_or_app _ _ _ (or_introl Hc)))
                  il ip G n1 k Γ1 T He1) as [Hex G1].
      destruct (IH2 Hs2 Hp2 Hu2 (fun c' Hc => Hloops c' (in_or_app _ _ _ (or_intror Hc)))
                  il ip G n1 k Γ1 T2 He2) as [_ G2].
      split; [exact Hex | split; [exact Hb | split; assumption]].
    - destruct Hstd as [Hsb Hsbody]. apply andb_prop in Hpure as [Hpb Hpbody].
      cbn [ty_expr] in H. destruct (find_fun lp P) as [fd | ]; [ | discriminate H].
      bind_in H u Ha. bind_in H u1 Hgh. bind_in H u2 Hf. bind_in H u3 Hcb. apply require_ok in Hcb.
      split; [eauto | ]. split; [exact Hcb | ].
      destruct (Hloops _ (or_introl eq_refl)) as (G' & T' & Hlt). cbn [loop_body] in Hlt.
      destruct (trCond_if_ty true G' b Hsb Hpb 0
                  (fun n1 => tr Δ Rs true body n1
                     (fun _ => ECall r lp [] (ghost_args true (ghost_vars Δ Rs (CWhile r lp b inv body)))
                                 (ERet AUnit)))
                  (fun _ => ERet AUnit) [] T' Hlt) as [Hb (n1 & Γ1 & T2 & He1 & _)].
      split; [exact Hb | ].
      exact (proj2 (IH Hsbody Hpbody Hund (fun c' Hc => Hloops c' (or_intror Hc)) true true G' n1 _ Γ1 T' He1)).
    - cbn [ty_expr] in H. destruct (find_fun p P) as [fd | ]; [ | discriminate H].
      bind_in H u Ha. bind_in H u1 Hgh. bind_in H u2 Hf. bind_in H u3 Hcb. apply require_ok in Hcb.
      split; [eauto | ]. split; [exact Hcb | ]. apply Hprocs.
      destruct (memb p (map pr_name procs)) eqn:E; [apply memb_In, E | discriminate Hund].
  Qed.

  Lemma cgood_loops : forall c r lp b inv body, cgood c -> In (CWhile r lp b inv body) (loops c) ->
    copy_base r = true /\ wcond_ok Δ b /\ cgood body.
  Proof.
    induction c as [ | x t | a i t | a | c1 IH1 c2 IH2 | b c1 IH1 c2 IH2 | r lp b inv body IH | r p];
      intros r0 lp0 b0 inv0 body0 Hg H; cbn [loops cgood cmd_ok] in H, Hg; try contradiction.
    - destruct Hg as [G1 G2]. apply in_app_or in H as [H | H]; eauto.
    - destruct Hg as (_ & G1 & G2). apply in_app_or in H as [H | H]; eauto.
    - destruct Hg as (Hr & Hb & Hbody). destruct H as [E | H]; [ | eauto].
      injection E as <- _ <- _ <-. auto.
  Qed.

  Lemma cgood_ok : forall m c, cgood c ->
    (forall c', In c' (loops c) -> loop_fact Δ m P Sp procs Rs c') -> wcmd_ok Δ m P Sp procs Rs c.
  Proof.
    intros m. induction c as [ | x t | a i t | a | c1 IH1 c2 IH2 | b c1 IH1 c2 IH2 | r lp b inv body IH | r p];
      intros Hg Hl; cbn [cgood cmd_ok loops] in Hg, Hl; cbn [wcmd_ok cmd_ok]; try exact Hg.
    - destruct Hg as [G1 G2].
      split; [apply IH1 | apply IH2]; try assumption; intros c' Hc; apply Hl, in_or_app; auto.
    - destruct Hg as (Hb & G1 & G2). split; [exact Hb | ].
      split; [apply IH1 | apply IH2]; try assumption; intros c' Hc; apply Hl, in_or_app; auto.
    - destruct Hg as (Hr & Hb & _). split; [exact Hr | split; [exact Hb | ]]. apply Hl. now left.
  Qed.
End Types.

(** ** Scopes *)

Section Scopes.
  Variable Δ : senv.

  (** A term without reads is over the integers and the arrays of Δ. *)
  Lemma pterm_names : forall t, wterm_ok Δ t -> pure t = true ->
    incl (tvars (pterm t)) (names_of TyInt Δ) /\ incl (tlens (pterm t)) (names_len Δ).
  Proof.
    induction t as [x | z | t1 IH1 t2 IH2 | t1 IH1 t2 IH2 | a | r a i IH]; intros Hok Hp;
      cbn [wterm_ok pure pterm tvars tlens] in *.
    - split; [intros y [<- | []]; apply names_of_iff, assoc_some_In, Hok | intros y []].
    - split; intros y [].
    - destruct Hok as [H1 H2]. apply andb_prop in Hp as [P1 P2].
      destruct (IH1 H1 P1) as [A1 B1]. destruct (IH2 H2 P2) as [A2 B2]. split; apply incl_app; assumption.
    - destruct Hok as [H1 H2]. apply andb_prop in Hp as [P1 P2].
      destruct (IH1 H1 P1) as [A1 B1]. destruct (IH2 H2 P2) as [A2 B2]. split; apply incl_app; assumption.
    - split; [intros y [] | intros y [<- | []]].
      apply names_len_iff. exists TyArr. split; [apply assoc_some_In, Hok | reflexivity].
    - discriminate Hp.
  Qed.

  Lemma cmp_scoped : forall t1 t2, wterm_ok Δ t1 -> wterm_ok Δ t2 -> pure t1 = true -> pure t2 = true ->
    scoped Δ (FLt (pterm t1) (pterm t2)) /\ scoped Δ (FLe (pterm t1) (pterm t2)) /\
    scoped Δ (FEq (pterm t1) (pterm t2)).
  Proof.
    intros t1 t2 H1 H2 P1 P2.
    destruct (pterm_names t1 H1 P1) as [A1 B1]. destruct (pterm_names t2 H2 P2) as [A2 B2].
    repeat split; apply scoped_intro; cbn [fvars fbvars flens kappas_ok];
      first [reflexivity | apply incl_app; assumption | solve [intros y []]].
  Qed.

  Lemma wcond_scoped : forall b, wcond_ok Δ b -> scoped Δ (wcond_formula b).
  Proof.
    intros b [Hp Hok]. destruct b as [t1 t2 | t1 t2 | t1 t2]; destruct Hok as [H1 H2];
      cbn [cond_pure] in Hp; apply andb_prop in Hp as [P1 P2];
      destruct (cmp_scoped t1 t2 H1 H2 P1 P2) as (A & B & C); assumption.
  Qed.

  Lemma not_scoped : forall Γ p, scoped Γ p -> scoped Γ (FNot p).
  Proof. intros Γ p H. exact H. Qed.

  Lemma assign_scoped : forall x t, assoc x Δ = Some TyInt -> wterm_ok Δ t -> pure t = true ->
    scoped Δ (FEq (TVar x) (pterm t)).
  Proof. intros x t Hx Ht Hp. exact (proj2 (proj2 (cmp_scoped (WVar x) t Hx Ht eq_refl Hp))). Qed.

  Hypothesis HΔ : delta_ok Δ = true.

  (** The hypotheses [x = old.x] of the triple of a procedure. *)
  Lemma entry_hyps_scoped : Forall (scoped (Δ ++ old_ctx Δ)) (entry_hyps Δ).
  Proof.
    apply Forall_forall. intros p Hp. unfold entry_hyps in Hp. apply in_map_iff in Hp as ([y T] & <- & Hin).
    cbn [fst snd].
    assert (Hold : In (old_name y, T) (Δ ++ old_ctx Δ)).
    { apply in_or_app. right. unfold old_ctx. exact (in_map (fun p => (old_name (fst p), snd p)) Δ (y, T) Hin). }
    assert (Hy : In (y, T) (Δ ++ old_ctx Δ)) by (apply in_or_app; now left).
    destruct (delta_ty Δ HΔ y T (delta_assoc Δ HΔ y T Hin)) as [-> | ->]; cbn [entry_eq];
      apply scoped_intro; cbn [fvars fbvars flens kappas_ok tvars tlens app];
      try reflexivity; try solve [intros z []].
    - intros z [<- | [<- | []]]; apply names_of_iff; assumption.
    - intros z [<- | [<- | []]]; apply names_len_iff; exists TyArr; (split; [assumption | reflexivity]).
  Qed.
End Scopes.

(** ** The facts of the pass Known *)

Lemma extend_all : forall (Q : formula -> Prop) K p, Forall Q K -> Q p -> Forall Q (extend K p).
Proof.
  intros Q K p HK Hp. unfold extend. destruct (is_ftrue p); [exact HK | ].
  apply Forall_app. split; [exact HK | constructor; [exact Hp | constructor]].
Qed.

Lemma kill_all : forall (Q : formula -> Prop) X K, Forall Q K -> Forall Q (kill X K).
Proof.
  intros Q X K H. apply Forall_forall. intros p Hp. apply filter_In in Hp as [Hp _].
  exact (proj1 (Forall_forall Q K) H p Hp).
Qed.

Lemma inter_all : forall (Q : formula -> Prop) K1 K2, Forall Q K1 -> Forall Q (inter K1 K2).
Proof.
  intros Q K1 K2 H. apply Forall_forall. intros p Hp. apply filter_In in Hp as [Hp _].
  exact (proj1 (Forall_forall Q K1) H p Hp).
Qed.

(** What [kill X] keeps mentions no variable of [X]. *)
Lemma kill_free : forall X K p y, In p (kill X K) -> In y X -> ~ In y (fnames p).
Proof.
  intros X K p y Hp Hy Hn. apply filter_In in Hp as [_ Hp]. apply negb_true_iff in Hp.
  assert (E : existsb (fun y => memb y X) (fnames p) = true).
  { apply existsb_exists. exists y. split; [exact Hn | apply memb_In, Hy]. }
  congruence.
Qed.

Section KnownFacts.
  Variable P : prog.
  Variable Sp : hspec.
  Variable Δ : senv.
  Variable procs : list wproc.
  (** The scope of the triple: Δ, with [old.x] inside a procedure. *)
  Variable ctx : list (string * ty).
  Hypothesis Hctx : forall p, scoped Δ p -> scoped ctx p.

  (** The entry of the table for a loop: its name, a stable context over
      the scope that mentions no variable the body modifies. *)
  Definition entry_ok (e : string * list formula) (c : cmd) : Prop :=
    match c with
    | CWhile _ lp _ _ body =>
        fst e = lp /\ Forall (scoped ctx) (snd e) /\
        forall p y, In p (snd e) -> In y (wmod procs body) -> ~ In y (fnames p)
    | _ => False
    end.

  Lemma assign_fact_scoped : forall x t K,
    (assoc x Δ = Some TyInt /\ wterm_ok Δ t) \/
    (assoc x Δ = Some TyArr /\ exists b, t = WVar b /\ assoc b Δ = Some TyArr) ->
    Forall (scoped ctx) K -> Forall (scoped ctx) (assign_fact Δ x t K).
  Proof.
    intros x t K Hg HK. unfold assign_fact, state_type.
    destruct Hg as [[Hx Ht] | [Hx _]]; rewrite Hx; [ | exact HK].
    destruct (pure t && negb (memb x (tvars (pterm t)))) eqn:E; [ | exact HK].
    apply andb_prop in E as [Hp _].
    apply extend_all; [exact HK | apply Hctx, (assign_scoped Δ x t Hx Ht Hp)].
  Qed.

  Lemma known_facts : forall c K, cgood P Sp Δ procs c -> Forall (scoped ctx) (invs c) ->
    Forall (scoped ctx) K ->
    Forall (scoped ctx) (fst (known procs Δ K c)) /\ Forall2 entry_ok (snd (known procs Δ K c)) (loops c).
  Proof.
    induction c as [ | x t | a i t | a | c1 IH1 c2 IH2 | b c1 IH1 c2 IH2 | r lp b inv body IH | r p];
      intros K Hg Hi HK; cbn [cgood cmd_ok invs] in Hg, Hi; cbn [known loops].
    - split; [exact HK | constructor].
    - split; [apply assign_fact_scoped; [exact Hg | apply kill_all, HK] | constructor].
    - split; [apply kill_all, HK | constructor].
    - split; [apply kill_all, HK | constructor].
    - destruct Hg as [G1 G2]. apply Forall_app in Hi as [I1 I2].
      specialize (IH1 K G1 I1 HK). destruct (known procs Δ K c1) as [K1 T1]. cbn [fst snd] in IH1.
      destruct IH1 as [HK1 HT1].
      specialize (IH2 K1 G2 I2 HK1). destruct (known procs Δ K1 c2) as [K2 T2]. cbn [fst snd] in IH2 |- *.
      destruct IH2 as [HK2 HT2]. split; [exact HK2 | apply Forall2_app; assumption].
    - destruct Hg as (Hb & G1 & G2). apply Forall_app in Hi as [I1 I2].
      pose proof (Hctx _ (wcond_scoped Δ b Hb)) as Hsb.
      specialize (IH1 (extend K (wcond_formula b)) G1 I1 (extend_all _ K _ HK Hsb)).
      destruct (known procs Δ (extend K (wcond_formula b)) c1) as [K1 T1]. cbn [fst snd] in IH1.
      destruct IH1 as [HK1 HT1].
      specialize (IH2 (extend K (FNot (wcond_formula b))) G2 I2 (extend_all _ K _ HK (not_scoped _ _ Hsb))).
      destruct (known procs Δ (extend K (FNot (wcond_formula b))) c2) as [K2 T2]. cbn [fst snd] in IH2 |- *.
      destruct IH2 as [HK2 HT2]. split; [apply inter_all, HK1 | apply Forall2_app; assumption].
    - destruct Hg as (Hr & Hb & Gb). apply Forall_cons_iff in Hi as [Hinv Hi].
      pose proof (Hctx _ (wcond_scoped Δ b Hb)) as Hsb.
      assert (HR : Forall (scoped ctx) (kill (wmod procs body) K)) by apply kill_all, HK.
      assert (HRI : Forall (scoped ctx) (extend (kill (wmod procs body) K) inv)) by (apply extend_all; assumption).
      specialize (IH (extend (extend (kill (wmod procs body) K) inv) (wcond_formula b)) Gb Hi
                    (extend_all _ _ _ HRI Hsb)).
      cbv zeta.
      destruct (known procs Δ (extend (extend (kill (wmod procs body) K) inv) (wcond_formula b)) body)
        as [K1 T1].
      cbn [fst snd] in IH |- *. destruct IH as [_ HT].
      split; [apply extend_all; [exact HRI | exact (not_scoped _ _ Hsb)] | ].
      constructor; [ | exact HT]. cbn [entry_ok fst snd].
      split; [reflexivity | split; [exact HR | ]]. intros p y Hp Hy. exact (kill_free _ _ p y Hp Hy).
    - split; [apply kill_all, HK | constructor].
  Qed.

  Lemma entries_names : forall Rs cs, Forall2 entry_ok Rs cs -> map fst Rs = map loop_lp cs.
  Proof.
    intros Rs cs H. induction H as [|e c Rs cs He _ IH]; cbn [map]; [reflexivity | ].
    f_equal; [ | exact IH]. destruct c; try contradiction. exact (proj1 He).
  Qed.

  (** Under distinct names of loops, the stable context of a loop is the
      one the pass recorded for it. *)
  Lemma known_at : forall Rs cs, Forall2 entry_ok Rs cs -> NoDup (map loop_lp cs) ->
    forall r lp b inv body, In (CWhile r lp b inv body) cs ->
    Forall (scoped ctx) (known_R Rs lp) /\
    (forall p y, In p (known_R Rs lp) -> In y (wmod procs body) -> ~ In y (fnames p)).
  Proof.
    intros Rs cs HF Hnd r lp b inv body Hin.
    assert (Hex : exists e, In e Rs /\ entry_ok e (CWhile r lp b inv body)).
    { clear Hnd. revert Hin. induction HF as [|e c Rs cs He _ IH]; intros Hin; [destruct Hin | ].
      destruct Hin as [-> | Hin]; [exists e; split; [now left | exact He] | ].
      destruct (IH Hin) as (e' & Hin' & He'). exists e'. split; [now right | exact He']. }
    destruct Hex as ([lp' R] & HinR & El & Hsc & Hfree). cbn [fst snd] in El, Hsc, Hfree. subst lp'.
    assert (E : known_R Rs lp = R).
    { unfold known_R. rewrite (nodup_in_assoc Rs lp R); [reflexivity | | exact HinR].
      rewrite (entries_names Rs cs HF). exact Hnd. }
    rewrite E. split; assumption.
  Qed.
End KnownFacts.

(** ** One triple of an admissible program

    The main command from its precondition, or the body of a procedure
    from P ∧ x̄ = old.x̄: the translation is typed, the procedures of the
    loops and their contracts are in the program, their names are
    distinct.  Then the command and the bodies of its loops are as the
    simulation asks. *)

Section Triple.
  Variable P : prog.
  Variable Sp : hspec.
  Variable Δ : senv.
  Variable procs : list wproc.
  Hypothesis HΔ : delta_ok Δ = true.
  Hypothesis HP : NoDup (map fd_name P).
  Hypothesis HSp : NoDup (map fst Sp).
  Hypothesis Htyped : forall fd, In fd P -> ty_fun MTrans P Sp Δ fd = Ok tt.
  Hypothesis Hprocs : forall p, In p (map pr_name procs) ->
    exists pr, find_proc p procs = Some pr /\ proc_fact Δ P Sp p pr.

  Variable ctx : list (string * ty).
  Hypothesis Hctx : forall p, scoped Δ p -> scoped ctx p.

  Variable K0 : list formula.
  Variable c : cmd.
  Variable Rs : rtable.
  Hypothesis HRs : Rs = snd (known procs Δ K0 c).
  Hypothesis HK0 : Forall (scoped ctx) K0.
  Hypothesis Hstd : std_cmd c.
  Hypothesis Hpure : conds_pure c = true.
  Hypothesis Hund : undeclared (map pr_name procs) c = [].
  Hypothesis Hinvs : Forall (scoped ctx) (invs c).
  Hypothesis Hnd : NoDup (map loop_lp (loops c)).
  Hypothesis Hfuns : forall c', In c' (loops c) -> In (fst (loop_entry procs Δ Rs c')) P.
  Hypothesis Hspecs : forall c', In c' (loops c) -> In (snd (loop_entry procs Δ Rs c')) Sp.
  Hypothesis Hty : exists ip G T,
    ty_expr MTrans P Sp Δ ip G [] (tr Δ Rs false c 0 (fun _ => ERet AUnit)) = Ok T.

  Lemma triple_typed : forall c', In c' (loops c) -> loop_typed P Sp Δ Rs c'.
  Proof.
    intros c' Hc. destruct c' as [ | | | | | | r lp b inv body | ]; try exact I.
    exists (ghosts_of Sp lp), TyUnit.
    exact (ty_fun_body MTrans P Sp Δ _ (Htyped _ (Hfuns _ Hc))).
  Qed.

  Lemma triple_good : cgood P Sp Δ procs c.
  Proof.
    destruct Hty as (ip & G & T & H).
    exact (proj2 (tr_good P Sp Δ HΔ procs Rs Hprocs c Hstd Hpure Hund triple_typed false ip G 0 _ [] T H)).
  Qed.

  Lemma triple_known : forall r lp b inv body, In (CWhile r lp b inv body) (loops c) ->
    Forall (scoped ctx) (known_R Rs lp) /\
    (forall p y, In p (known_R Rs lp) -> In y (wmod procs body) -> ~ In y (fnames p)).
  Proof.
    intros r lp b inv body Hin.
    apply (known_at procs ctx Rs (loops c)) with (r := r) (b := b) (inv := inv); [ | exact Hnd | exact Hin].
    rewrite HRs. exact (proj2 (known_facts P Sp Δ procs ctx Hctx c K0 triple_good Hinvs HK0)).
  Qed.

  Lemma triple_fun : forall r lp b inv body, In (CWhile r lp b inv body) (loops c) ->
    fun_fact P Sp lp (loop_contract procs Δ Rs r lp b inv body).
  Proof.
    intros r lp b inv body Hc. split.
    - exists (fst (loop_entry procs Δ Rs (CWhile r lp b inv body))). split; [ | split; reflexivity].
      exact (find_fun_self P _ HP (Hfuns _ Hc)).
    - unfold hcontract_of.
      rewrite (nodup_in_assoc Sp lp (loop_contract procs Δ Rs r lp b inv body) HSp (Hspecs _ Hc)). reflexivity.
  Qed.

  Lemma triple_loop_fact : forall m, (forall p, scoped ctx p -> scoped (ictx m Δ) p) ->
    forall c', In c' (loops c) -> loop_fact Δ m P Sp procs Rs c'.
  Proof.
    intros m Hm c' Hc.
    destruct c' as [ | | | | | | r lp b inv body | ]; try exact I. cbn [loop_fact].
    split; [exact (triple_fun r lp b inv body Hc) | ]. constructor.
    - apply Hm. exact (proj1 (Forall_forall _ _) Hinvs inv (loops_inv c r lp b inv body Hc)).
    - apply Forall_forall. intros p Hp. apply Hm.
      exact (proj1 (Forall_forall _ _) (proj1 (triple_known r lp b inv body Hc)) p Hp).
  Qed.

  (** The command, in the mode [m] of its triple. *)
  Theorem triple_ok : forall m, (forall p, scoped ctx p -> scoped (ictx m Δ) p) ->
    wcmd_ok Δ m P Sp procs Rs c.
  Proof. intros m Hm. exact (cgood_ok P Sp Δ procs Rs m c triple_good (triple_loop_fact m Hm)). Qed.

  (** The loops of the command, nested ones included. *)
  Theorem triple_loops : (forall p, scoped ctx p -> scoped (Δ ++ old_ctx Δ) p) ->
    forall r lp b inv body, In (CWhile r lp b inv body) (loops c) ->
    copy_base r = true /\ wcond_ok Δ b /\ loop_fact Δ VLoop P Sp procs Rs (CWhile r lp b inv body) /\
    wcmd_ok Δ VLoop P Sp procs Rs body /\
    (forall p y, In p (known_R Rs lp) -> In y (wmod procs body) -> ~ In y (fnames p)).
  Proof.
    intros Hm r lp b inv body Hin.
    destruct (cgood_loops P Sp Δ procs c r lp b inv body triple_good Hin) as (Hr & Hb & Hg).
    split; [exact Hr | split; [exact Hb | split; [exact (triple_loop_fact VLoop Hm _ Hin) | split]]].
    - apply (cgood_ok P Sp Δ procs Rs VLoop body Hg). intros c' Hc.
      apply (triple_loop_fact VLoop Hm). exact (loops_sub c r lp b inv body Hin c' Hc).
    - exact (proj2 (triple_known r lp b inv body Hin)).
  Qed.
End Triple.
