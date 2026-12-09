(** * The agreement of the two algorithms at every program

    [agree_all]: for every numbered admissible program the obligations
    of algorithm 1 are all valid exactly when those of algorithm 2 on
    the translation are, and the two syntactic checks of [modifies] give
    the same answer ([agree_at] of Vc/AgreeSpec.v at every program).

    Both sides are lists of [flatten] of a formula, so they are compared
    triple by triple ([flatten_sem] of Logic/Wsem.v):

    - algorithm 1 lists, for every procedure and then for the main
      command, the triple and the bodies of its loops ([vc_side]);
    - algorithm 2 lists the procedures of the table, the procedures of
      all the loops, then the client ([hoare_side]);
    - a procedure against its function, the main command against the
      client, the body of a loop against the procedure of the loop: the
      three theorems of Vc/Sim.v ([proc_agree], [main_agree],
      [loop_agree]), stated here over the lists of obligations
      ([proc_iff], [client_iff], [loop_iff]); their premises are the
      facts of Vc/Source.v about an admissible program ([main_facts],
      [proc_facts]).

    [modifies]: the writes of the translation of a command are within X
    exactly when [mod] of the command is ([tr_writes]); the procedure of
    a loop always passes, its [modifies] being [mod] of its body
    ([loop_mods]).

    The agreement is of validity, not of truth in one valuation: in one
    valuation the two formulas may differ ([agree_not_pointwise]). *)

From Stdlib Require Import String List Bool ZArith Setoid.
Import ListNotations.
From Liquid.Common Require Import Result Assoc.
From Liquid.Logic Require Import Formula Subst Obligation.
From Liquid.Lang Require Import Typing(tenv, nu, distinct, distinct_NoDup).
From Liquid.Refine Require Import Env(fnames, scoped, scoped_mono).
From Liquid.Refine Require Import Spec(extend, scope_of).
From Liquid.Refine Require Import Wp(wpf(..), flatten).
From Liquid.Refine Require Import Check(client_scope).
From Hoare.Logic Require Import Valid Wpf Wsem.
From Hoare.Lang Require Import Names Syntax Typing.
From Hoare.HoareTy Require Import Spec Gen Index.
From Hoare.HoareTy Require Import Check(pre_hyps, fun_obligations, prog_obligations, client_obligations).
From Hoare.While Require Import Syntax Mod Known Number Translate.
From Hoare.Vc Require Import Wp Check AgreeSpec Agree SimCond Sim Source.

Local Open Scope list_scope.

(** ** Lists *)

Lemma all_valid_flat_map : forall {A} (f : A -> list obligation) l,
  all_valid (flat_map f l) <-> forall x, In x l -> all_valid (f x).
Proof.
  intros A f l. unfold all_valid. split.
  - intros H x Hx ob Hob. apply H, in_flat_map. eauto.
  - intros H ob Hob. apply in_flat_map in Hob as (x & Hx & Hob). exact (H x Hx ob Hob).
Qed.

(** The hypotheses of a triple are its precondition. *)
Lemma wvalid_fold : forall φ w, wvalid (fold_left extend φ []) w <-> wvalid φ w.
Proof.
  intros φ w. unfold wvalid. split; intros H ki ρ Hl Hh; apply (H ki ρ Hl).
  - apply fold_extend_holds. split; [constructor | exact Hh].
  - apply fold_extend_holds in Hh. exact (proj2 Hh).
Qed.

Lemma flat_map_nil : forall {A B} (f : A -> list B) l x, flat_map f l = [] -> In x l -> f x = [].
Proof.
  intros A B f l x. induction l as [|a l IH]; intros H Hin; [destruct Hin | ].
  cbn [flat_map] in H. apply app_eq_nil in H as [H1 H2].
  destruct Hin as [<- | Hin]; [exact H1 | exact (IH H2 Hin)].
Qed.

Lemma NoDup_map_app : forall {A B} (g : A -> B) l1 l2,
  NoDup (map g (l1 ++ l2)) -> NoDup (map g l1) /\ NoDup (map g l2).
Proof.
  intros A B g l1 l2 H. rewrite map_app in H.
  split; [exact (NoDup_app_remove_r _ _ H) | exact (NoDup_app_remove_l _ _ H)].
Qed.

Lemma NoDup_map_flat_map : forall {A B C} (g : B -> C) (F : A -> list B) l x,
  NoDup (map g (flat_map F l)) -> In x l -> NoDup (map g (F x)).
Proof.
  intros A B C g F l x. induction l as [|a l IH]; intros H Hin; [destruct Hin | ].
  cbn [flat_map] in H. apply NoDup_map_app in H as [H1 H2].
  destruct Hin as [<- | Hin]; [exact H1 | exact (IH H2 Hin)].
Qed.

Lemma forallb_map_ext : forall {A B} (f : A -> bool) (g : B -> bool) (h : A -> B) l,
  (forall x, In x l -> f x = g (h x)) -> forallb f l = forallb g (map h l).
Proof.
  intros A B f g h l. induction l as [|a l IH]; intros H; cbn [forallb map]; [reflexivity | ].
  rewrite (H a (or_introl eq_refl)), IH; [reflexivity | ]. intros x Hx. apply H. now right.
Qed.

Lemma find_proc_self : forall procs pr, NoDup (map pr_name procs) -> In pr procs ->
  find_proc (pr_name pr) procs = Some pr.
Proof.
  intros procs pr Hnd Hin. induction procs as [|d procs IH]; [destruct Hin | ].
  inversion Hnd as [|? ? Hn Hnd']; subst. cbn [find_proc].
  destruct (String.eqb_spec (pr_name d) (pr_name pr)) as [E | Hne].
  - f_equal. destruct Hin as [<- | Hin]; [reflexivity | ]. exfalso. apply Hn. rewrite E. apply in_map, Hin.
  - destruct Hin as [<- | Hin]; [contradiction | exact (IH Hnd' Hin)].
Qed.

(** ** [modifies] of a translated command *)

Lemma subset_app : forall l1 l2 X, subset (l1 ++ l2) X = subset l1 X && subset l2 X.
Proof. intros l1 l2 X. unfold subset. apply forallb_app. Qed.

Lemma subset_nodup : forall l X, subset (nodup string_dec l) X = subset l X.
Proof.
  intros l X. apply Bool.eq_iff_eq_true. rewrite !subset_In. split; intros H x Hx; apply H.
  - apply nodup_In, Hx.
  - apply nodup_In in Hx. exact Hx.
Qed.

(** The evaluation of a term writes nothing. *)
Lemma trTerm_writes : forall Sp X t n k bk, (forall a n', writes_within Sp X (k a n') = bk) ->
  writes_within Sp X (trTerm t n k) = bk.
Proof.
  intros Sp X. induction t as [x | z | t1 IH1 t2 IH2 | t1 IH1 t2 IH2 | a | r a i IH]; intros n k bk Hk;
    cbn [trTerm].
  - cbn [writes_within]. apply Hk.
  - apply Hk.
  - apply IH1. intros a1 n1. apply IH2. intros a2 n2. cbn [writes_within]. apply Hk.
  - apply IH1. intros a1 n1. apply IH2. intros a2 n2. cbn [writes_within]. apply Hk.
  - cbn [writes_within]. apply Hk.
  - apply IH. intros ai n1. cbn [writes_within]. apply Hk.
Qed.

Lemma trCond_writes : forall Sp X b n k bk, (forall cnd n', writes_within Sp X (k cnd n') = bk) ->
  writes_within Sp X (trCond b n k) = bk.
Proof.
  intros Sp X b n k bk Hk. destruct b as [t1 t2 | t1 t2 | t1 t2]; cbv beta iota zeta delta [trCond];
    apply trTerm_writes; intros a1 n1; apply trTerm_writes; intros a2 n2; apply Hk.
Qed.

(** The writes of ⟦c⟧ₖ are within X exactly when [mod(c)] and the writes
    of [k] are. *)
Lemma tr_writes : forall Δ m P Sp procs Rs X il c, wcmd_ok Δ m P Sp procs Rs c -> forall n k bk,
  (forall n', writes_within Sp X (k n') = bk) ->
  writes_within Sp X (tr Δ Rs il c n k) = subset (wmod procs c) X && bk.
Proof.
  intros Δ m P Sp procs Rs X il.
  induction c as [ | x t | a i t | a | c1 IH1 c2 IH2 | b c1 IH1 c2 IH2 | r lp b inv body IH | r p];
    intros Hok n k bk Hk; cbn [wcmd_ok cmd_ok] in Hok; cbn [tr wmod].
  - rewrite Hk. reflexivity.
  - apply trTerm_writes. intros a n1. cbn [writes_within]. rewrite Hk. reflexivity.
  - apply trTerm_writes. intros ai n1. apply trTerm_writes. intros av n2. cbn [writes_within].
    rewrite Hk. reflexivity.
  - cbn [writes_within]. rewrite Hk. reflexivity.
  - destruct Hok as [H1 H2].
    rewrite (IH1 H1 n _ (subset (wmod procs c2) X && bk)) by (intros n1; apply IH2; assumption).
    rewrite subset_app. apply andb_assoc.
  - destruct Hok as (_ & H1 & H2).
    rewrite (trCond_writes Sp X b n _ ((subset (wmod procs c1) X && bk) && (subset (wmod procs c2) X && bk))).
    + rewrite subset_app. destruct (subset (wmod procs c1) X), (subset (wmod procs c2) X), bk; reflexivity.
    + intros cnd n1. cbn [writes_within]. rewrite (IH1 H1 n1 k bk Hk), (IH2 H2 n1 k bk Hk). reflexivity.
  - destruct Hok as (_ & _ & [[_ Hc] _]). cbn [writes_within]. rewrite Hc, Hk.
    cbn [loop_contract hc_mod]. unfold wmods. rewrite subset_nodup. reflexivity.
  - destruct Hok as (_ & pr & Hf & [[_ Hc] _]). cbn [writes_within]. rewrite Hc, Hk. cbn [hc_mod].
    unfold proc_mod. rewrite Hf. reflexivity.
Qed.

(** ** The translation, by parts *)

Definition tspec (W : wprog) : hspec := map tr_contract (w_procs W) ++ map snd (all_loops W).

Definition tprog (W : wprog) : prog := map (tr_proc W) (w_procs W) ++ map fst (all_loops W).

Definition tclient (W : wprog) : client :=
  mkClient (w_pre W) (tr (w_delta W) (main_Rs W) false (w_main W) 0 (fun _ => ERet AUnit)) (w_post W).

Lemma translate_eq : forall W, translate W = (tspec W, tprog W, tclient W).
Proof. reflexivity. Qed.

(** The procedures of the loops: those of the bodies of the procedures,
    then those of the main command. *)
Lemma in_all_loops : forall W e, In e (all_loops W) <->
  (exists pr c', In pr (w_procs W) /\ In c' (loops (pr_body pr)) /\
     e = loop_entry (w_procs W) (w_delta W) (proc_Rs W pr) c') \/
  (exists c', In c' (loops (w_main W)) /\ e = loop_entry (w_procs W) (w_delta W) (main_Rs W) c').
Proof.
  intros W e. unfold all_loops. rewrite in_app_iff, in_flat_map. split.
  - intros [(pr & Hpr & He) | He].
    + rewrite tr_loops_map in He. apply in_map_iff in He as (c' & E & Hc). left. exists pr, c'. auto.
    + rewrite tr_loops_map in He. apply in_map_iff in He as (c' & E & Hc). right. exists c'. auto.
  - intros [(pr & c' & Hpr & Hc & ->) | (c' & Hc & ->)].
    + left. exists pr. split; [exact Hpr | ]. rewrite tr_loops_map. apply in_map, Hc.
    + right. rewrite tr_loops_map. apply in_map, Hc.
Qed.

(** ** An admissible program *)

Section Program.
  Variable W : wprog.
  (** The names of [number], the admissibility of the source. *)
  Hypothesis Hstd : Forall (fun pr => std_cmd (pr_body pr)) (w_procs W) /\ std_cmd (w_main W).
  Hypothesis Hok : source_ok W = Ok tt.

  Local Notation Δ := (w_delta W).
  Local Notation procs := (w_procs W).
  Local Notation Sp := (tspec W).
  Local Notation P := (tprog W).

  Lemma src_parts : procs_named W = true /\ undeclared_calls W = [] /\ prog_invs_scoped W = true /\
    prog_all conds_pure W = true /\ typed_prog MTrans Δ Sp P = true /\
    typed_client MTrans Δ Sp P (tclient W) = true /\ spec_ok Δ Sp P = true.
  Proof. exact (source_ok_parts W Hok). Qed.

  Lemma src_prog : delta_ok Δ = true /\ NoDup (map fd_name P) /\
    forall fd, In fd P -> ty_fun MTrans P Sp Δ fd = Ok tt.
  Proof.
    destruct src_parts as (_ & _ & _ & _ & H & _).
    exact (ty_prog_parts MTrans Δ Sp P (typed_prog_ok MTrans Δ Sp P H)).
  Qed.

  Lemma src_delta : delta_ok Δ = true.
  Proof. exact (proj1 src_prog). Qed.

  Lemma src_spec : NoDup (map fst Sp) /\
    forall fd, In fd P -> hcontract_ok Δ (fd_params fd) (fd_ret fd) (hcontract_of Sp (fd_name fd)) = true.
  Proof.
    destruct src_parts as (_ & _ & _ & _ & _ & _ & H).
    destruct (spec_ok_parts Δ Sp P H) as (H1 & _ & H3). exact (conj H1 H3).
  Qed.

  Lemma main_scoped : Forall (scoped Δ) (w_pre W) /\ scoped Δ (w_post W).
  Proof.
    destruct (accepted_scoped W Hok) as [H1 H2]. split; [ | exact H2].
    apply Forall_forall. intros q Hq. exact (proj1 (forallb_forall _ _) H1 q Hq).
  Qed.

  (** *** Where the functions and the contracts are *)

  Lemma proc_in_prog : forall pr, In pr procs -> In (tr_proc W pr) P.
  Proof. intros pr H. unfold tprog. apply in_or_app. left. apply in_map, H. Qed.

  Lemma proc_in_spec : forall pr, In pr procs -> In (tr_contract pr) Sp.
  Proof. intros pr H. unfold tspec. apply in_or_app. left. apply in_map, H. Qed.

  Lemma loop_in_prog : forall e, In e (all_loops W) -> In (fst e) P.
  Proof. intros e H. unfold tprog. apply in_or_app. right. apply in_map, H. Qed.

  Lemma loop_in_spec : forall e, In e (all_loops W) -> In (snd e) Sp.
  Proof. intros e H. unfold tspec. apply in_or_app. right. apply in_map, H. Qed.

  (** *** The procedures of the table *)

  Lemma src_procs_nodup : NoDup (map pr_name procs).
  Proof.
    destruct src_parts as (H & _). unfold procs_named in H. apply andb_prop in H as [H _].
    exact (distinct_NoDup _ H).
  Qed.

  Lemma src_contract : forall pr, In pr procs ->
    hcontract_of Sp (pr_name pr) = mkHC [] (pr_pre pr) (pr_post pr) (pr_mod pr).
  Proof.
    intros pr Hin. unfold hcontract_of.
    rewrite (nodup_in_assoc Sp (pr_name pr) (mkHC [] (pr_pre pr) (pr_post pr) (pr_mod pr))
               (proj1 src_spec) (proc_in_spec pr Hin)).
    reflexivity.
  Qed.

  Lemma src_proc_fact : forall pr, In pr procs -> proc_fact Δ P Sp (pr_name pr) pr.
  Proof.
    intros pr Hin. destruct src_prog as (HΔ & HP & _).
    pose proof (proj2 src_spec (tr_proc W pr) (proc_in_prog pr Hin)) as Hc.
    cbn [tr_proc fd_name fd_params fd_ret] in Hc. rewrite (src_contract pr Hin) in Hc.
    destruct (hcontract_ok_parts _ _ _ _ Hc) as (Hpre & Hpost & _).
    cbn [hc_ghost hc_pre hc_post app] in Hpre, Hpost.
    split; [split | split].
    - exists (tr_proc W pr). split; [ | split; reflexivity].
      exact (find_fun_self P (tr_proc W pr) HP (proc_in_prog pr Hin)).
    - exact (src_contract pr Hin).
    - exact Hpre.
    - exact Hpost.
  Qed.

  Lemma src_Hprocs : forall p, In p (map pr_name procs) ->
    exists pr, find_proc p procs = Some pr /\ proc_fact Δ P Sp p pr.
  Proof.
    intros p Hp. apply in_map_iff in Hp as (pr & <- & Hin). exists pr.
    split; [exact (find_proc_self procs pr src_procs_nodup Hin) | exact (src_proc_fact pr Hin)].
  Qed.

  (** *** The names of the loops are distinct *)

  Lemma src_loops_nodup : NoDup (map (fun e => fd_name (fst e)) (all_loops W)).
  Proof.
    destruct src_prog as (_ & HP & _). unfold tprog in HP. apply NoDup_map_app in HP as [_ HP].
    rewrite map_map in HP. exact HP.
  Qed.

  Lemma main_loops_nodup : NoDup (map loop_lp (loops (w_main W))).
  Proof.
    pose proof src_loops_nodup as H. unfold all_loops in H. apply NoDup_map_app in H as [_ H].
    rewrite tr_loops_map, map_map, loop_entry_names in H. exact H.
  Qed.

  Lemma proc_loops_nodup : forall pr, In pr procs -> NoDup (map loop_lp (loops (pr_body pr))).
  Proof.
    intros pr Hin. pose proof src_loops_nodup as H. unfold all_loops in H.
    apply NoDup_map_app in H as [H _].
    pose proof (NoDup_map_flat_map _ _ procs pr H Hin) as H'. cbv beta in H'.
    rewrite tr_loops_map, map_map, loop_entry_names in H'. exact H'.
  Qed.

  (** *** The triples *)

  (** What the simulation asks of the loops of a triple. *)
  Definition loops_ok (Rs : rtable) (c : cmd) : Prop :=
    forall r lp b inv body, In (CWhile r lp b inv body) (loops c) ->
      copy_base r = true /\ wcond_ok Δ b /\ loop_fact Δ VLoop P Sp procs Rs (CWhile r lp b inv body) /\
      wcmd_ok Δ VLoop P Sp procs Rs body /\
      (forall p y, In p (known_R Rs lp) -> In y (wmod procs body) -> ~ In y (fnames p)).

  Lemma main_facts :
    wcmd_ok Δ VMain P Sp procs (main_Rs W) (w_main W) /\ loops_ok (main_Rs W) (w_main W).
  Proof.
    destruct src_prog as (HΔ & HP & Hty). destruct src_spec as (HSp & _).
    destruct src_parts as (_ & Hund & Hinv & Hpure & _ & Hcl & _).
    unfold undeclared_calls in Hund. cbv zeta in Hund. apply app_eq_nil in Hund as [_ Hund].
    unfold prog_invs_scoped in Hinv. cbv zeta in Hinv. apply andb_prop in Hinv as [_ Hinv].
    unfold invs_scoped in Hinv.
    unfold prog_all in Hpure. apply andb_prop in Hpure as [_ Hpure].
    assert (Hinvs : Forall (scoped Δ) (invs (w_main W))).
    { apply Forall_forall. intros q Hq. exact (proj1 (forallb_forall _ _) Hinv q Hq). }
    assert (Htyc : exists ip G T,
              ty_expr MTrans P Sp Δ ip G [] (tr Δ (main_Rs W) false (w_main W) 0 (fun _ => ERet AUnit)) = Ok T).
    { unfold typed_client in Hcl. apply is_ok_iff in Hcl as (T & Hcl). unfold ty_client in Hcl.
      bind_in Hcl u Hsc. exists false, [], T. exact Hcl. }
    assert (Hfuns : forall c', In c' (loops (w_main W)) -> In (fst (loop_entry procs Δ (main_Rs W) c')) P).
    { intros c' Hc. apply loop_in_prog, in_all_loops. right. exists c'. auto. }
    assert (Hspecs : forall c', In c' (loops (w_main W)) -> In (snd (loop_entry procs Δ (main_Rs W) c')) Sp).
    { intros c' Hc. apply loop_in_spec, in_all_loops. right. exists c'. auto. }
    split.
    - exact (triple_ok P Sp Δ procs HΔ HP HSp Hty src_Hprocs Δ (fun p H => H) (w_pre W) (w_main W)
               (main_Rs W) eq_refl (proj1 main_scoped) (proj2 Hstd) Hpure Hund Hinvs main_loops_nodup
               Hfuns Hspecs Htyc VMain (fun p H => H)).
    - exact (triple_loops P Sp Δ procs HΔ HP HSp Hty src_Hprocs Δ (fun p H => H) (w_pre W) (w_main W)
               (main_Rs W) eq_refl (proj1 main_scoped) (proj2 Hstd) Hpure Hund Hinvs main_loops_nodup
               Hfuns Hspecs Htyc
               (fun p H => scoped_mono Δ (Δ ++ old_ctx Δ) p (incl_appl _ (incl_refl _)) H)).
  Qed.

  Lemma proc_facts : forall pr, In pr procs ->
    wcmd_ok Δ VProc P Sp procs (proc_Rs W pr) (pr_body pr) /\ loops_ok (proc_Rs W pr) (pr_body pr).
  Proof.
    intros pr Hin. destruct src_prog as (HΔ & HP & Hty). destruct src_spec as (HSp & _).
    destruct src_parts as (_ & Hund & Hinv & Hpure & _).
    unfold undeclared_calls in Hund. cbv zeta in Hund. apply app_eq_nil in Hund as [Hund _].
    pose proof (flat_map_nil _ _ pr Hund Hin) as Hund'. cbv beta in Hund'.
    unfold prog_invs_scoped in Hinv. cbv zeta in Hinv. apply andb_prop in Hinv as [Hinv _].
    pose proof (proj1 (forallb_forall _ _) Hinv pr Hin) as Hinv'. cbv beta in Hinv'.
    unfold invs_scoped in Hinv'.
    unfold prog_all in Hpure. apply andb_prop in Hpure as [Hpure _].
    pose proof (proj1 (forallb_forall _ _) Hpure pr Hin) as Hpure'. cbv beta in Hpure'.
    pose proof (proj1 (Forall_forall _ _) (proj1 Hstd) pr Hin) as Hstd'. cbv beta in Hstd'.
    assert (Hmono : forall p, scoped Δ p -> scoped (Δ ++ old_ctx Δ) p).
    { intros p. apply scoped_mono, incl_appl, incl_refl. }
    assert (Hinvs : Forall (scoped (Δ ++ old_ctx Δ)) (invs (pr_body pr))).
    { apply Forall_forall. intros q Hq. exact (proj1 (forallb_forall _ _) Hinv' q Hq). }
    assert (HK0 : Forall (scoped (Δ ++ old_ctx Δ)) (proc_pre W pr)).
    { unfold proc_pre. apply Forall_app. split; [ | exact (entry_hyps_scoped Δ HΔ)].
      destruct (src_proc_fact pr Hin) as (_ & Hpre & _). apply Forall_forall. intros q Hq.
      apply Hmono. exact (proj1 (Forall_forall _ _) Hpre q Hq). }
    assert (Htyc : exists ip G T,
              ty_expr MTrans P Sp Δ ip G [] (tr Δ (proc_Rs W pr) false (pr_body pr) 0 (fun _ => ERet AUnit))
              = Ok T).
    { exists true, (ghosts_of Sp (pr_name pr)), TyUnit.
      exact (ty_fun_body MTrans P Sp Δ (tr_proc W pr) (Hty _ (proc_in_prog pr Hin))). }
    assert (Hfuns : forall c', In c' (loops (pr_body pr)) ->
              In (fst (loop_entry procs Δ (proc_Rs W pr) c')) P).
    { intros c' Hc. apply loop_in_prog, in_all_loops. left. exists pr, c'. auto. }
    assert (Hspecs : forall c', In c' (loops (pr_body pr)) ->
              In (snd (loop_entry procs Δ (proc_Rs W pr) c')) Sp).
    { intros c' Hc. apply loop_in_spec, in_all_loops. left. exists pr, c'. auto. }
    split.
    - exact (triple_ok P Sp Δ procs HΔ HP HSp Hty src_Hprocs (Δ ++ old_ctx Δ) Hmono (proc_pre W pr)
               (pr_body pr) (proc_Rs W pr) eq_refl HK0 Hstd' Hpure' Hund' Hinvs (proc_loops_nodup pr Hin)
               Hfuns Hspecs Htyc VProc (fun p H => H)).
    - exact (triple_loops P Sp Δ procs HΔ HP HSp Hty src_Hprocs (Δ ++ old_ctx Δ) Hmono (proc_pre W pr)
               (pr_body pr) (proc_Rs W pr) eq_refl HK0 Hstd' Hpure' Hund' Hinvs (proc_loops_nodup pr Hin)
               Hfuns Hspecs Htyc (fun p H => H)).
  Qed.

  (** *** Triple against triple *)

  Lemma client_iff :
    all_valid (client_obligations Δ Sp P (tclient W)) <->
    all_valid (flatten (fold_left extend (w_pre W) [])
                 (wp procs Δ (main_Rs W) true client_scope (w_main W)
                    (WGoal (LResult client_scope) (w_post W)))).
  Proof.
    unfold client_obligations, tclient. cbn [cl_pre cl_body cl_post].
    rewrite gen_flatten, !flatten_sem, !wvalid_fold.
    exact (main_agree Δ src_delta P Sp procs (main_Rs W) client_scope (w_main W) (w_pre W) (w_post W)
             (proj1 main_facts) (proj1 main_scoped) (proj2 main_scoped)).
  Qed.

  Lemma proc_iff : forall pr, In pr procs ->
    all_valid (fun_obligations Δ Sp P (tr_proc W pr)) <->
    all_valid (flatten (fold_left extend (proc_pre W pr) [])
                 (wp procs Δ (proc_Rs W pr) true (pr_name pr) (pr_body pr)
                    (WGoal (LResult (pr_name pr)) (pr_post pr)))).
  Proof.
    intros pr Hin. unfold fun_obligations, pre_hyps. cbn [tr_proc fd_name fd_params fd_body].
    rewrite (src_contract pr Hin). cbn [hc_pre hc_post].
    rewrite gen_flatten, !flatten_sem, !wvalid_fold. unfold proc_pre.
    destruct (src_proc_fact pr Hin) as (_ & Hpre & Hpost).
    exact (proc_agree Δ src_delta P Sp procs (proc_Rs W pr) (pr_name pr) (pr_body pr) (pr_pre pr)
             (pr_post pr) (proj1 (proc_facts pr Hin)) Hpre Hpost).
  Qed.

  Lemma loop_iff : forall Rs c0, loops_ok Rs c0 -> forall c', In c' (loops c0) ->
    all_valid (fun_obligations Δ Sp P (fst (loop_entry procs Δ Rs c'))) <->
    all_valid (loop_ob procs Δ Rs true c').
  Proof.
    intros Rs c0 H c' Hc'. pose proof (loops_are_loops c0 c' Hc') as Hl.
    destruct c' as [ | | | | | | r lp b inv body | ]; try (exfalso; exact Hl).
    destruct (H r lp b inv body Hc') as (Hr & Hb & Hlf & Hbody & Hfree).
    unfold fun_obligations, pre_hyps. cbn [loop_entry fst fd_name fd_params fd_body loop_lp loop_ob].
    rewrite (proj2 (proj1 Hlf)). unfold body_hyps.
    rewrite gen_flatten, !flatten_sem, !wvalid_fold.
    exact (loop_agree Δ src_delta P Sp procs Rs r lp b inv body Hr Hb Hlf Hbody Hfree).
  Qed.

  (** The procedure of a loop passes the check of [modifies]. *)
  Lemma loop_mods : forall Rs c0, loops_ok Rs c0 -> forall c', In c' (loops c0) ->
    writes_within Sp (hc_mod (hcontract_of Sp (fd_name (fst (loop_entry procs Δ Rs c')))))
      (fd_body (fst (loop_entry procs Δ Rs c'))) = true.
  Proof.
    intros Rs c0 H c' Hc'. pose proof (loops_are_loops c0 c' Hc') as Hl.
    destruct c' as [ | | | | | | r lp b inv body | ]; try (exfalso; exact Hl).
    destruct (H r lp b inv body Hc') as (Hr & Hb & Hlf & Hbody & Hfree).
    cbn [loop_entry fst fd_name fd_body loop_lp]. rewrite (proj2 (proj1 Hlf)).
    cbn [loop_contract hc_mod loop_body].
    apply trCond_writes. intros cnd n1. cbn [writes_within].
    rewrite (tr_writes Δ VLoop P Sp procs Rs (wmods procs body) true body Hbody n1 _ true).
    - rewrite !andb_true_r. unfold wmods. apply subset_In. intros x Hx. apply nodup_In, Hx.
    - intros n'. cbn [writes_within]. rewrite (proj2 (proj1 Hlf)). cbn [loop_contract hc_mod].
      rewrite andb_true_r. apply subset_In. auto.
  Qed.

  (** *** The two lists *)

  Lemma triple_vcs_valid : forall Rs wR scope φ c ψ,
    all_valid (triple_vcs W Rs wR scope φ c ψ) <->
    all_valid (flatten (fold_left extend φ []) (wp procs Δ Rs wR scope c (WGoal (LResult scope) ψ))) /\
    forall c', In c' (loops c) -> all_valid (loop_ob procs Δ Rs wR c').
  Proof.
    intros Rs wR scope φ c ψ. unfold triple_vcs.
    rewrite all_valid_app, loop_obligations_map, all_valid_flat_map. reflexivity.
  Qed.

  (** Algorithm 1: every procedure, then the main command, each with its
      loops. *)
  Lemma vc_side : all_valid (vc_obligations W) <->
    (forall pr, In pr procs ->
       all_valid (flatten (fold_left extend (proc_pre W pr) [])
                    (wp procs Δ (proc_Rs W pr) true (pr_name pr) (pr_body pr)
                       (WGoal (LResult (pr_name pr)) (pr_post pr)))) /\
       forall c', In c' (loops (pr_body pr)) -> all_valid (loop_ob procs Δ (proc_Rs W pr) true c')) /\
    (all_valid (flatten (fold_left extend (w_pre W) [])
                  (wp procs Δ (main_Rs W) true client_scope (w_main W)
                     (WGoal (LResult client_scope) (w_post W)))) /\
     forall c', In c' (loops (w_main W)) -> all_valid (loop_ob procs Δ (main_Rs W) true c')).
  Proof.
    unfold vc_obligations, vc_obligations_with, procs_obligations_with, triple_obligations_with.
    rewrite all_valid_app, all_valid_flat_map, triple_vcs_valid.
    split; intros [Hp Hm]; (split; [ | exact Hm]); intros pr Hin.
    - exact (proj1 (triple_vcs_valid _ _ _ _ _ _) (Hp pr Hin)).
    - exact (proj2 (triple_vcs_valid _ _ _ _ _ _) (Hp pr Hin)).
  Qed.

  (** Algorithm 2: the same triples, the procedures of the loops after
      the procedures of the table. *)
  Lemma hoare_side :
    all_valid (prog_obligations Δ Sp P ++ client_obligations Δ Sp P (tclient W)) <->
    (forall pr, In pr procs ->
       all_valid (fun_obligations Δ Sp P (tr_proc W pr)) /\
       forall c', In c' (loops (pr_body pr)) ->
         all_valid (fun_obligations Δ Sp P (fst (loop_entry procs Δ (proc_Rs W pr) c')))) /\
    (all_valid (client_obligations Δ Sp P (tclient W)) /\
     forall c', In c' (loops (w_main W)) ->
       all_valid (fun_obligations Δ Sp P (fst (loop_entry procs Δ (main_Rs W) c')))).
  Proof.
    unfold prog_obligations. rewrite all_valid_app, all_valid_flat_map. split.
    - intros [Hf Hc]. split; [intros pr Hin; split | split; [exact Hc | ]].
      + apply Hf, proc_in_prog, Hin.
      + intros c' Hc'. apply Hf, loop_in_prog, in_all_loops. left. exists pr, c'. auto.
      + intros c' Hc'. apply Hf, loop_in_prog, in_all_loops. right. exists c'. auto.
    - intros [Hp [Hc Hm]]. split; [ | exact Hc]. intros fd Hin. unfold tprog in Hin.
      apply in_app_or in Hin as [Hin | Hin]; apply in_map_iff in Hin as (x & <- & Hx).
      + exact (proj1 (Hp x Hx)).
      + apply in_all_loops in Hx as [(pr & c' & Hpr & Hc' & ->) | (c' & Hc' & ->)].
        * exact (proj2 (Hp pr Hpr) c' Hc').
        * exact (Hm c' Hc').
  Qed.

  (** *** The agreement *)

  Theorem agree_obs : all_valid (vc_obligations W) <->
    all_valid (prog_obligations Δ Sp P ++ client_obligations Δ Sp P (tclient W)).
  Proof.
    rewrite vc_side, hoare_side. split; intros [Hp Hm]; split.
    - intros pr Hin. destruct (Hp pr Hin) as [Ha Hb]. split.
      + exact (proj2 (proc_iff pr Hin) Ha).
      + intros c' Hc'. exact (proj2 (loop_iff _ _ (proj2 (proc_facts pr Hin)) c' Hc') (Hb c' Hc')).
    - destruct Hm as [Ha Hb]. split.
      + exact (proj2 client_iff Ha).
      + intros c' Hc'. exact (proj2 (loop_iff _ _ (proj2 main_facts) c' Hc') (Hb c' Hc')).
    - intros pr Hin. destruct (Hp pr Hin) as [Ha Hb]. split.
      + exact (proj1 (proc_iff pr Hin) Ha).
      + intros c' Hc'. exact (proj1 (loop_iff _ _ (proj2 (proc_facts pr Hin)) c' Hc') (Hb c' Hc')).
    - destruct Hm as [Ha Hb]. split.
      + exact (proj1 client_iff Ha).
      + intros c' Hc'. exact (proj1 (loop_iff _ _ (proj2 main_facts) c' Hc') (Hb c' Hc')).
  Qed.

  Theorem agree_mods : vc_mods_ok W = mods_ok Sp P.
  Proof.
    unfold vc_mods_ok, mods_ok, tprog. rewrite forallb_app.
    assert (H2 : forallb (fun fd => writes_within Sp (hc_mod (hcontract_of Sp (fd_name fd))) (fd_body fd))
                   (map fst (all_loops W)) = true).
    { apply forallb_forall. intros fd Hin. apply in_map_iff in Hin as (e & <- & He).
      apply in_all_loops in He as [(pr & c' & Hpr & Hc' & ->) | (c' & Hc' & ->)].
      - exact (loop_mods _ _ (proj2 (proc_facts pr Hpr)) c' Hc').
      - exact (loop_mods _ _ (proj2 main_facts) c' Hc'). }
    rewrite H2, andb_true_r. apply forallb_map_ext. intros pr Hin.
    cbn [tr_proc fd_name fd_body]. rewrite (src_contract pr Hin). cbn [hc_mod].
    rewrite (tr_writes Δ VProc P Sp procs (proc_Rs W pr) (pr_mod pr) false (pr_body pr)
               (proj1 (proc_facts pr Hin)) 0 _ true) by (intros n'; reflexivity).
    symmetry. apply andb_true_r.
  Qed.
End Program.

(** ** Every program *)

Theorem agree_all : forall W0,
  agree_at mods_ok prog_obligations client_obligations number translate vc_obligations vc_mods_ok
    source_ok W0.
Proof.
  intros W0. unfold agree_at. cbv zeta. intros Hok. rewrite translate_eq. cbv beta iota.
  split; [exact (agree_obs (number W0) (number_std W0) Hok) | exact (agree_mods (number W0) (number_std W0) Hok)].
Qed.

(** ** Validity, not truth in one valuation

    [agree_all] equates the validity of the two lists, and [sim] of
    Vc/SimRel.v, behind it, two statements, each over all the valuations of
    its side that have non-negative array lengths and satisfy the
    hypotheses.  In one valuation the two formulas may differ.  For
    [x := 1 + 2] against [x = 0] algorithm 1 substitutes: its formula is
    the goal [1 + 2 = 0], false in every valuation.  Algorithm 2 names
    the sum: its formula is the conjunction of the goal [true], the
    precondition of [+], and of a node [WAll "tmp.0"] over the
    implication [tmp.0 = 1 + 2 ⇒ tmp.0 = 0].  In a fixed valuation
    [wsem] passes the node [WAll] and checks the implication at the
    value the valuation gives [tmp.0]: in the zero valuation it is
    true, in a valuation with [tmp.0 = 3] it is false.  Neither list is
    valid, as the theorem asks: a valuation with [tmp.0 = 3] and
    non-negative lengths refutes the obligation of algorithm 2, the
    zero valuation that of algorithm 1. *)

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition add_prog : wprog :=
  mkWProg [("x", TyInt)] [] [] (CAssign "x" (WAdd (WNum 1) (WNum 2))) (FEq (TVar "x") (TConst 0)).

Definition zero_val : valuation := mkVal (fun _ => 0) (fun _ => false) (fun _ => 0).

Example agree_not_pointwise : forall ki,
  let t := trace_of add_prog in
  (wsem ki zero_val (trace_index t) /\ ~ wsem ki zero_val (trace_wp t)) /\
  ~ all_valid (trace_obs t) /\ ~ all_valid (trace_vcs t).
Proof.
  intros ki. vm_compute. split; [split | split].
  - split; [reflexivity | intros H; discriminate H].
  - intros H. discriminate H.
  - intros H.
    specialize (H _ (or_introl eq_refl) no_kappa (mkVal (fun _ => 3) (fun _ => false) (fun _ => 0))).
    cbv in H. assert (E : 3 = 0) by (apply H; [intros a C; discriminate C | repeat constructor]).
    discriminate E.
  - intros H. specialize (H _ (or_introl eq_refl) no_kappa zero_val).
    cbv in H. assert (E : 3 = 0) by (apply H; [intros a C; discriminate C | constructor]).
    discriminate E.
Qed.
