(** * Contracts of lecture 10: conditions over the state and Hoare types

    The guarantees of the development, stated as [Prop] definitions so
    that their exact form is kernel-checked independently of their
    proofs.  A contract followed by a theorem [..._holds] is proved; one
    without a theorem is an open obligation, stated precisely but not
    proved.  [make assumptions] checks that every proved contract is
    closed under the global context.

    Stage 0 fixes the contracts that cross the stages: the evaluator
    (stage 1), the operational guarantee of algorithm 2 (stage 4), the
    agreement of the two algorithms and the guarantee of algorithm 1
    (stage 6).  The functions they speak of do not exist yet; the section
    [Interfaces] takes them as variables with their exact signatures, so
    a statement is the closed definition applied to the implementation
    once it exists, and its text does not change.  The contracts local to
    one stage are stated with it:

    - stage 2: the contracts of the primitives, [set] and [pop] among
      them, agree with their semantics; [gen] is the unfolding of the
      index ([HoareTy/Index.v]);
    - stage 3: what the checker of algorithm 2 accepts with a sound
      oracle is accepted in the sense of [hoare_accepted] and
      [client_accepted];
    - stage 5: the conditional lemma of [Known];
    - stage 7: the inferred invariant is accepted by algorithm 1;
    - stage 8: the soundness of the split of [t ≠ u] and of the table of
      lemmas, and the lemma of demonstration 3;
    - stage 9: what the check of the heap variant accepts is typed and
      valid; demonstration 2, accepted with [a ≠ b] and stuck without
      it; the guarantee of the heap variant against its own evaluator
      ([Heap/Sound.v]);
    - level 3: the computed index denotes the composition of [wret],
      [wbind] and [wOf]; the embedding of the language of lecture 9.

    The milestone of agreement, a slice of stages 5–6, adds what the
    check of algorithm 1 accepts with a sound oracle, and the agreement
    of the two algorithms at the two programs of Examples/ReadCall.v,
    at every pre- and postcondition of the main triple.  Stage 6 adds
    the agreement at a procedure with a loop whose procedure has ghost
    parameters (Examples/ProcLoop.v).  Step 8 of the order of work adds
    the agreement at every program (Vc/SimCond.v, Vc/SimRel.v,
    Vc/Sim.v, Vc/Source.v, Vc/AgreeAll.v) and, from it and the guarantee
    of stage 4, the guarantee of algorithm 1.

    Proved already: the names (stage 0), the model (decision 7), the
    evaluator (stage 1), the primitives and the index (stage 2), the
    acceptance by the checker (stage 3), the operational guarantee of
    algorithm 2 for procedures, as a member of the model with fuel and
    for clients (stage 4, HoareTy/Sound.v), the acceptance by
    [check_program] and the agreement at the two programs (the
    milestone), the agreement at the procedure with a loop (stage 6),
    the agreement at every program and the guarantee of algorithm 1
    (step 8 of the order of work),
    the acceptance of an inferred invariant (stage 7), the split of
    [t ≠ u], the table of lemmas, the lemma of demonstration 3 and the
    acceptance of its program (stage 8), the acceptance by the check of
    the heap variant and both outcomes of demonstration 2 (stage 9). *)

From Stdlib Require Import String List Bool Arith ZArith.
Import ListNotations.
From Liquid.Common Require Import Assoc Result.
From Liquid.Logic Require Import Formula Obligation.
From Liquid.Lang Require Import Typing(has_dot).
From Liquid.Lang Require Import Eval(value(..), env, bind_params).
From Liquid.Refine Require Import Env(hold).
From Hoare.Model Require Import MonoHTT ReadWrite.
From Hoare.Logic Require Import Valid.
From Hoare.Lang Require Import Names Syntax Store.
From Hoare.HoareTy Require Import Spec.
From Hoare.While Require Import Syntax.
From Hoare.Vc Require Import AgreeSpec.

Local Open Scope string_scope.

(** ** Names (stage 0) *)

(** The split of a name at its last dot is unique. *)
Definition name_split_unique : Prop :=
  forall p y, has_dot y = false -> split_last (p ++ "." ++ y) = Some (p, y).

Theorem name_split_unique_holds : name_split_unique.
Proof. exact split_last_app. Qed.

(** Every reserved form is read back by [classify]: the forms are
    pairwise disjoint and injective in their parts. *)
Definition name_forms_disjoint : Prop :=
  forall n r y, copy_base r = true -> var_name y = true ->
    classify (rd_name n) = KRd n /\ classify (cl_name n) = KCl n /\
    classify (tmp_name n) = KTmp n /\ classify (loop_name n) = KLoop n /\
    classify (copy_name r y) = KCopy r y /\ classify (old_name y) = KOld y /\
    classify (gh_name y) = KGh y.

Theorem name_forms_disjoint_holds : name_forms_disjoint.
Proof. exact classify_forms. Qed.

(** No name a [let] may bind, in either mode, is a copy, an [old.y] or a
    [gh.y]. *)
Definition bound_names_not_generated : Prop :=
  forall m x r y, let_ok m x = true -> copy_base r = true -> var_name y = true ->
    x <> copy_name r y /\ x <> old_name y /\ x <> gh_name y.

Theorem bound_names_not_generated_holds : bound_names_not_generated.
Proof. exact let_not_generated. Qed.

(** ** The model (decision 7) *)

(** [read] and [write] of one variable are derivable in the total model
    from [get], [put], [bind] and [conseq] (Model/ReadWrite.v). *)
Definition read_write_total : Prop :=
  forall (St T : Type) (proj : St -> T) (upd : St -> T -> St),
    inhabited (ST St (fun _ => True) T (fun r s s' => r = proj s /\ s' = s)) /\
    forall v, inhabited (ST St (fun _ => True) unit (fun _ s s' => s' = upd s v)).

Theorem read_write_total_holds : read_write_total.
Proof.
  intros St T proj upd. split; [|intros v]; constructor;
    [exact (read St T proj) | exact (write St T upd v)].
Qed.

(** ** The contracts across the stages *)

Section Interfaces.

(** Stage 1: the evaluator and the checker of types, in either mode. *)
Variable evalFuel : nat -> prog -> store -> env -> expr -> answer.
Variable typed_prog : mode -> senv -> hspec -> prog -> bool.
Variable typed_client : mode -> senv -> hspec -> prog -> client -> bool.

(** Stage 2: the scopes and sorts of the contracts, and the syntactic
    check of [modifies]. *)
Variable spec_ok : senv -> hspec -> prog -> bool.
Variable mods_ok : hspec -> prog -> bool.

(** Stages 2–3: the obligations of algorithm 2. *)
Variable prog_obligations : senv -> hspec -> prog -> list obligation.
Variable client_obligations : senv -> hspec -> prog -> client -> list obligation.

(** Stages 5–6: the numbering pass, the translation into ANF with its
    contracts and its client, the obligations of algorithm 1 for the
    main triple, the procedures and their loops, and its check of
    [modifies]. *)
Variable number : wprog -> wprog.
Variable translate : wprog -> hspec * prog * client.
Variable vc_obligations : wprog -> list obligation.
Variable vc_mods_ok : wprog -> bool.

(** Stages 5–6: the admissibility of a source program, which the
    checker of algorithm 1 decides before its obligations — every
    invariant is over its source scope, no condition reads an array,
    the translation is typed in translation mode, its contracts are
    scoped ([source_ok] of Vc/Check.v).  The statements
    about a source program assume this one predicate, not a copy of
    their own, so that a check of the checker is a premise of the
    statements as well.  Without the purity of conditions they fail:
    [wp] reads a condition as a formula, which has no reads, so
    [if a[0] = 0 then skip else skip] has a typed translation and no
    obligation of algorithm 1, while algorithm 2 has the goal of the
    bounds of [a[0]], and the run on an empty [a] is stuck. *)
Variable source_ok : wprog -> result string unit.

(** A run of a procedure on arguments; ghost arguments are not run. *)
Definition run_fun (k : nat) (P : prog) (σ : store) (f : string) (vs : list value) : answer :=
  match find_fun f P with
  | Some fd =>
      match bind_params (fd_params fd) vs with
      | Some ρ => evalFuel k P σ ρ (fd_body fd)
      | None => Stuck (SType "arity")
      end
  | None => Stuck (SType "unknown function")
  end.

(** Algorithm 2 accepts a program when its types, the scopes of its
    contracts and its [modifies] check, and every obligation is valid;
    the oracle only decides which valid obligations it can see. *)
Definition hoare_accepted (m : mode) (Δ : senv) (Sp : hspec) (P : prog) : Prop :=
  typed_prog m Δ Sp P = true /\ spec_ok Δ Sp P = true /\ mods_ok Sp P = true /\
  all_valid (prog_obligations Δ Sp P).

Definition client_accepted (m : mode) (Δ : senv) (Sp : hspec) (P : prog) (cl : client) : Prop :=
  typed_client m Δ Sp P cl = true /\ all_valid (client_obligations Δ Sp P cl).

(** *** The evaluator (stage 1) *)

Definition eval_value_mono : Prop :=
  forall k k' P σ ρ e v σ', k <= k' ->
    evalFuel k P σ ρ e = Value v σ' -> evalFuel k' P σ ρ e = Value v σ'.

(** A typed program run from an admissible state is stuck only on the
    bounds of an array or on an empty array. *)
Definition eval_stuck_typed : Prop :=
  forall m Δ Sp P fd vs σ k why,
    typed_prog m Δ Sp P = true -> In fd P -> vals_typed (fd_params fd) vs ->
    admissible Δ σ -> run_fun k P σ (fd_name fd) vs = Stuck why -> bounds_or_empty why.

Definition eval_admissible : Prop :=
  forall m Δ Sp P fd vs σ k v σ',
    typed_prog m Δ Sp P = true -> In fd P -> vals_typed (fd_params fd) vs ->
    admissible Δ σ -> run_fun k P σ (fd_name fd) vs = Value v σ' -> admissible Δ σ'.

(** *** The operational guarantee of algorithm 2 (stage 4) *)

Definition fun_answer_ok (Δ : senv) (fd : fundef) (c : hcontract) (vs gvs : list value)
  (σ : store) (a : answer) : Prop :=
  match a with
  | Value v σ' =>
      admissible Δ σ' /\ post_holds c (fd_params fd) vs gvs v σ σ' /\ agree_outside (hc_mod c) σ σ'
  | Timeout => True
  | Stuck _ => False
  end.

(** For any values of the ghost parameters under which the precondition
    holds, a run of an accepted procedure times out or returns with the
    postcondition, an admissible state and the variables outside
    [modifies] unchanged; it is never stuck. *)
Definition hoare_fun_sound : Prop :=
  forall m Δ Sp P fd c vs gvs σ,
    hoare_accepted m Δ Sp P -> In fd P -> assoc (fd_name fd) Sp = Some c ->
    vals_typed (fd_params fd) vs -> vals_typed (hc_ghost c) gvs ->
    admissible Δ σ -> pre_holds c (fd_params fd) vs gvs σ ->
    forall k, fun_answer_ok Δ fd c vs gvs σ (run_fun k P σ (fd_name fd) vs).

Definition run_opt (a : answer) : option (value * store) :=
  match a with Value v σ' => Some (v, σ') | _ => None end.

(** The first half as a member of the model with fuel: for fixed
    arguments and ghost values, the run is an element of [STf]; [Timeout]
    and [Stuck] both become [None], so excluding [Stuck] stays with
    [hoare_fun_sound]. *)
Definition hoare_fun_in_STf : Prop :=
  forall m Δ Sp P fd c vs gvs,
    hoare_accepted m Δ Sp P -> In fd P -> assoc (fd_name fd) Sp = Some c ->
    vals_typed (fd_params fd) vs -> vals_typed (hc_ghost c) gvs ->
    exists r : STf store (fun σ => admissible Δ σ /\ pre_holds c (fd_params fd) vs gvs σ)
                   value (fun v σ σ' => admissible Δ σ' /\ post_holds c (fd_params fd) vs gvs v σ σ'
                                        /\ agree_outside (hc_mod c) σ σ'),
      forall k σ, proj1_sig r k σ = run_opt (run_fun k P σ (fd_name fd) vs).

(** The client form (decision 11). *)
Definition hoare_client_sound : Prop :=
  forall m Δ Sp P cl σ,
    hoare_accepted m Δ Sp P -> client_accepted m Δ Sp P cl ->
    admissible Δ σ -> Forall (hold σ) (cl_pre cl) ->
    forall k, match evalFuel k P σ [] (cl_body cl) with
              | Value _ σ' => admissible Δ σ' /\ hold σ' (cl_post cl)
              | Timeout => True
              | Stuck _ => False
              end.

(** *** Agreement and the guarantee of algorithm 1 (stage 6) *)

(** For an admissible numbered program, the obligations of algorithm 1
    on the whole program are all valid exactly when those of algorithm 2
    on its translation are, and the syntactic checks of [modifies] agree:
    [agree_at] of Vc/AgreeSpec.v at one program, the one definition the
    proofs share, and [agree_obligations] at every program. *)
Definition agree_obligations : Prop :=
  forall W0, agree_at mods_ok prog_obligations client_obligations number translate vc_obligations vc_mods_ok
               source_ok W0.

Definition vc_accepted (W0 : wprog) : Prop :=
  let W := number W0 in
  source_ok W = Ok tt /\ vc_mods_ok W = true /\ all_valid (vc_obligations W).

(** A program accepted by algorithm 1, run through its translation from
    an admissible state with the precondition, times out or ends with
    the postcondition; it is never stuck. *)
Definition vc_sound : Prop :=
  forall W0 σ, vc_accepted W0 ->
    let W := number W0 in
    let '(Sp, P, cl) := translate W in
    admissible (w_delta W) σ -> Forall (hold σ) (w_pre W) ->
    forall k, match evalFuel k P σ [] (cl_body cl) with
              | Value _ σ' => admissible (w_delta W) σ' /\ hold σ' (w_post W)
              | Timeout => True
              | Stuck _ => False
              end.

End Interfaces.

(** ** The implementations

    Imported after the section, whose variables bear the same names. *)

From Hoare.Lang Require Import Eval Typing EvalFacts.

(** *** The evaluator (stage 1) *)

Lemma run_fun_typed : forall m Δ Sp P fd vs σ k,
  typed_prog m Δ Sp P = true -> In fd P -> vals_typed (fd_params fd) vs -> admissible Δ σ ->
  typed_answer Δ (run_fun evalFuel k P σ (fd_name fd) vs) (fd_ret fd).
Proof.
  intros m Δ Sp P fd vs σ k HP Hin Hvs Hσ. apply typed_prog_ok in HP.
  destruct (body_typed m Δ Sp P fd vs σ k HP Hin Hvs Hσ) as (Ef & ρ & Eρ & H).
  unfold run_fun. rewrite Ef, Eρ. exact H.
Qed.

Theorem eval_value_mono_holds : eval_value_mono evalFuel.
Proof. intros k k' P σ ρ e v σ' Hle H. exact (evalFuel_value_mono k k' P σ ρ e v σ' Hle H). Qed.

Theorem eval_stuck_typed_holds : eval_stuck_typed evalFuel typed_prog.
Proof.
  intros m Δ Sp P fd vs σ k why HP Hin Hvs Hσ H.
  pose proof (run_fun_typed m Δ Sp P fd vs σ k HP Hin Hvs Hσ) as Ht. rewrite H in Ht. exact Ht.
Qed.

Theorem eval_admissible_holds : eval_admissible evalFuel typed_prog.
Proof.
  intros m Δ Sp P fd vs σ k v σ' HP Hin Hvs Hσ H.
  pose proof (run_fun_typed m Δ Sp P fd vs σ k HP Hin Hvs Hσ) as Ht. rewrite H in Ht. exact (proj2 Ht).
Qed.

(** *** The contracts of the primitives (stage 2) *)

From Liquid.Common Require Import Result.
From Liquid.Lang Require Import Typing(nu).
From Liquid.Refine Require Import Spec(contract(..), c_pre, c_post).
From Liquid.Refine Require Import Wp(flatten).
From Hoare.HoareTy Require Import Gen Index Env.

(** On arguments of the declared types that satisfy the precondition, a
    primitive is not stuck, and its result has its type and satisfies
    the postcondition. *)
Definition primitives_sound : Prop :=
  forall p vs ρp,
    Forall2 (fun v T => has_ty v T = true) vs (fst (prim_sig p)) ->
    bind_params (prim_params p) vs = Some ρp ->
    Forall (hold ρp) (c_pre (prim_contract p)) ->
    exists v, eval_prim p vs = Ok v /\ has_ty v (snd (prim_sig p)) = true /\
              hold ((nu, v) :: ρp) (c_post (prim_contract p)).

Theorem primitives_sound_holds : primitives_sound.
Proof. exact prim_spec_sound. Qed.

(** *** The generator unfolds the index (stage 2) *)

Definition gen_unfolds_index : Prop :=
  forall P Sp Δ scope Γ μ φ e ψ, gen P Sp Δ scope Γ μ φ e ψ = flatten φ (windex P Sp Δ scope Γ μ e ψ).

Theorem gen_unfolds_index_holds : gen_unfolds_index.
Proof. intros P Sp Δ scope. exact (gen_flatten P Sp Δ scope). Qed.

(** *** What algorithm 2 accepts is accepted (stage 3) *)

From Liquid.Refine Require Import Check(accepted).
From Hoare.HoareTy Require Import Check.

(** A program the checker accepts with a sound oracle: its types, the
    scopes of its contracts and its [modifies] check, and every
    obligation is valid.  The guarantee of stage 4 starts from here. *)
Definition check_prog_accepted : Prop :=
  forall C (oracle : obligation -> verdict C) m Δ Sp P,
    oracle_sound oracle -> accepted (check_prog oracle m Δ Sp P) = true ->
    hoare_accepted typed_prog spec_ok mods_ok prog_obligations m Δ Sp P.

Theorem check_prog_accepted_holds : check_prog_accepted.
Proof.
  intros C oracle m Δ Sp P Ho H.
  destruct (check_prog_valid oracle m Δ Sp P Ho H) as (H1 & H2 & H3 & H4).
  unfold hoare_accepted, typed_prog. rewrite H1. auto.
Qed.

Definition check_client_accepted : Prop :=
  forall C (oracle : obligation -> verdict C) m Δ Sp P cl,
    oracle_sound oracle -> accepted (check_client oracle m Δ Sp P cl) = true ->
    client_accepted typed_client client_obligations m Δ Sp P cl.

Theorem check_client_accepted_holds : check_client_accepted.
Proof.
  intros C oracle m Δ Sp P cl Ho H.
  destruct (check_client_valid oracle m Δ Sp P cl Ho H) as ((T & H1) & H2).
  unfold client_accepted, typed_client. rewrite H1. auto.
Qed.

(** *** The operational guarantee of algorithm 2 (stage 4) *)

From Hoare.HoareTy Require Import Sound.

(** A run of an accepted procedure under its contract. *)
Lemma run_fun_sound : forall m Δ Sp P fd c vs gvs σ k,
  hoare_accepted typed_prog spec_ok mods_ok prog_obligations m Δ Sp P -> In fd P ->
  assoc (fd_name fd) Sp = Some c ->
  vals_typed (fd_params fd) vs -> vals_typed (hc_ghost c) gvs ->
  admissible Δ σ -> pre_holds c (fd_params fd) vs gvs σ ->
  fun_answer_ok Δ fd c vs gvs σ (run_fun evalFuel k P σ (fd_name fd) vs).
Proof.
  intros m Δ Sp P fd c vs gvs σ k (HP & HS & HM & Hv) Hin Hc Hvs Hgvs Hσ Hpre.
  apply typed_prog_ok in HP.
  assert (Ec : hcontract_of Sp (fd_name fd) = c) by (unfold hcontract_of; rewrite Hc; reflexivity).
  subst c.
  destruct (fun_sound m Δ Sp P HP HS HM Hv fd vs gvs σ k Hin Hvs Hgvs Hσ Hpre) as (Ef & ρ & Eρ & H).
  unfold run_fun. rewrite Ef, Eρ. exact H.
Qed.

Theorem hoare_fun_sound_holds : hoare_fun_sound evalFuel typed_prog spec_ok mods_ok prog_obligations.
Proof.
  intros m Δ Sp P fd c vs gvs σ Ha Hin Hc Hvs Hgvs Hσ Hpre k.
  exact (run_fun_sound m Δ Sp P fd c vs gvs σ k Ha Hin Hc Hvs Hgvs Hσ Hpre).
Qed.

Theorem hoare_fun_in_STf_holds : hoare_fun_in_STf evalFuel typed_prog spec_ok mods_ok prog_obligations.
Proof.
  intros m Δ Sp P fd c vs gvs Ha Hin Hc Hvs Hgvs.
  unshelve eexists.
  - exists (fun k σ => run_opt (run_fun evalFuel k P σ (fd_name fd) vs)).
    intros k σ v σ' [Hσ Hpre] Hrun.
    pose proof (run_fun_sound m Δ Sp P fd c vs gvs σ k Ha Hin Hc Hvs Hgvs Hσ Hpre) as H.
    destruct (run_fun evalFuel k P σ (fd_name fd) vs) as [v0 σ0 | | why]; cbn in Hrun; try discriminate Hrun.
    injection Hrun as <- <-. exact H.
  - intros k σ. reflexivity.
Qed.

Theorem hoare_client_sound_holds :
  hoare_client_sound evalFuel typed_prog typed_client spec_ok mods_ok prog_obligations client_obligations.
Proof.
  intros m Δ Sp P cl σ (HP & HS & HM & Hv) (Hcl & Hcv) Hσ Hpre k.
  apply typed_prog_ok in HP. unfold typed_client in Hcl. apply is_ok_iff in Hcl as (T & Hcl).
  exact (client_sound m Δ Sp P HP HS HM Hv cl T σ k Hcl Hcv Hσ Hpre).
Qed.

(** *** The milestone of agreement (a slice of stages 5–6) *)

From Hoare.While Require Import Number Translate.
From Hoare.Vc Require Import Check Agree.
From Hoare.Examples Require Import ReadCall.

(** What algorithm 1 accepts with a sound oracle is accepted in the
    sense of [vc_accepted]: it is admissible, its [modifies] check, and
    every obligation is valid.  The guarantee of algorithm 1 starts
    from here. *)
Definition check_program_accepted : Prop :=
  forall C (oracle : obligation -> verdict C) W0,
    oracle_sound oracle -> accepted (check_program oracle W0) = true ->
    vc_accepted number vc_obligations vc_mods_ok source_ok W0.

Theorem check_program_accepted_holds : check_program_accepted.
Proof.
  intros C oracle W0 Ho H. destruct (check_program_valid oracle W0 Ho H) as (H1 & H2 & H3).
  split; [exact H1 | split; [exact H2 | exact H3]].
Qed.

(** The agreement at the two programs of Examples/ReadCall.v, at every
    pre- and postcondition of the main triple: [x := a[0]; y := x − x],
    and [call p] with the body [pop a] under the contracts
    {0 < len a} p {len a = len old.a − 1} and {⊤} p {⊤}. *)
Definition agree_read : Prop :=
  forall φ ψ, agree_at mods_ok prog_obligations client_obligations
                number translate vc_obligations vc_mods_ok source_ok (read_prog φ ψ).

Theorem agree_read_holds : agree_read.
Proof. intros φ ψ. exact (read_agree φ ψ). Qed.

Definition agree_call : Prop :=
  forall φ ψ,
    agree_at mods_ok prog_obligations client_obligations
      number translate vc_obligations vc_mods_ok source_ok (call_prog p_pop φ ψ) /\
    agree_at mods_ok prog_obligations client_obligations
      number translate vc_obligations vc_mods_ok source_ok (call_prog p_true φ ψ).

Theorem agree_call_holds : agree_call.
Proof. intros φ ψ. split; [exact (call_pop_agree φ ψ) | exact (call_true_agree φ ψ)]. Qed.

(** *** Loops with ghost parameters (stage 6) *)

From Hoare.Examples Require Import ProcLoop.

(** The agreement at the procedure [drain] of Examples/ProcLoop.v, whose
    loop has an invariant over [old.a] and a stable context over
    [old.x], and so the ghost parameters [gh.a], [gh.x] in its
    procedure; at every pre- and postcondition of the main triple
    [call drain]. *)
Definition agree_proc_loop : Prop :=
  forall φ ψ, agree_at mods_ok prog_obligations client_obligations
                number translate vc_obligations vc_mods_ok source_ok (procloop_prog φ ψ).

Theorem agree_proc_loop_holds : agree_proc_loop.
Proof. intros φ ψ. exact (procloop_agree φ ψ). Qed.

(** *** The agreement at every program and the guarantee of algorithm 1
    (step 8 of the order of work) *)

From Hoare.Vc Require Import AgreeAll.

(** The simulation of Vc/Sim.v, the facts of Vc/Source.v about an
    admissible program and the assembly of Vc/AgreeAll.v. *)
Theorem agree_obligations_holds :
  agree_obligations mods_ok prog_obligations client_obligations number translate vc_obligations vc_mods_ok
    source_ok.
Proof. exact agree_all. Qed.

(** By the agreement, a program accepted by algorithm 1 is translated
    into a program and a client accepted by algorithm 2; the guarantee
    is then that of the client. *)
Theorem vc_sound_holds : vc_sound evalFuel number translate vc_obligations vc_mods_ok source_ok.
Proof.
  intros W0 σ (Hok & Hm & Hv). cbv zeta.
  pose proof (agree_all W0 Hok) as Ha.
  pose proof (source_ok_parts (number W0) Hok) as (_ & _ & _ & _ & Hs).
  assert (Ecl : cl_pre (snd (translate (number W0))) = w_pre (number W0) /\
                cl_post (snd (translate (number W0))) = w_post (number W0)) by (split; reflexivity).
  destruct (translate (number W0)) as [[Sp P] cl]. cbn [snd] in Ecl. destruct Ecl as [E1 E2].
  destruct Ha as [Ha Em]. destruct Hs as (Hp & Hc & Hsp).
  apply Ha in Hv. apply all_valid_app in Hv as [Hv1 Hv2].
  intros Hσ Hpre k. rewrite <- E2.
  apply (hoare_client_sound_holds MTrans (w_delta (number W0)) Sp P cl σ);
    [ | | exact Hσ | rewrite E1; exact Hpre].
  - split; [exact Hp | split; [exact Hsp | split; [rewrite <- Em; exact Hm | exact Hv1]]].
  - split; [exact Hc | exact Hv2].
Qed.

(** *** The pass Known (stage 5) *)

(** The conditional lemma of Known, over obligations: if the
    obligations of algorithm 1 with the goal I on entry to every loop
    are valid — the entry and the preservation of every invariant among
    them — those with the goal I ∧ R are valid too.  R, the proposal of
    the pass, then causes no rejection of its own.  The plan states the
    lemma over runs: the known facts hold at every point a run reaches.
    Commands have no evaluator of their own (decision 2), and the
    evaluator of the translation has no points, so the lemma is stated
    for the goals R on entry to loops, the case the plan names.  Without
    the premise it fails: [while i < i inv false do skip] ends at once,
    and the pass records [false] after it.  Open (level 3). *)
Definition known_conditional : Prop :=
  forall W0, let W := number W0 in
    source_ok W = Ok tt ->
    all_valid (vc_obligations_with false W) -> all_valid (vc_obligations W).

(** *** The inference of invariants (stage 7) *)

From Hoare.Infer Require Import LoopTemplate Infer.

(** What the inference returns is the given program with other
    invariants, and algorithm 1 accepts it with a sound oracle: the
    guarantee of algorithm 1 applies to it, and the inference is not in
    the trusted base. *)
Definition infer_accepted : Prop :=
  forall C (oracle : obligation -> verdict C) W0 T log W' sol rep,
    oracle_sound oracle -> infer oracle W0 T = (log, Inferred W' sol rep) ->
    erase_invs W' = erase_invs (number W0) /\
    vc_accepted number vc_obligations vc_mods_ok source_ok W'.

Theorem infer_accepted_holds : infer_accepted.
Proof.
  intros C oracle W0 T log W' sol rep Ho H.
  destruct (infer_checked oracle W0 T log W' sol rep H) as [He Ha].
  split; [exact He | exact (check_program_accepted_holds C oracle W' Ho Ha)].
Qed.

(** *** Oracles over an oracle (stage 8) *)

From Liquid.Solver Require Import Prove(prove, prove_sound).
From Hoare.Oracle Require Import Neq Lemmas.
From Hoare.Examples Require Import Mult.

(** The split of [¬(t = u)] into [t < u] and [u < t] is exact: the
    parts valid make the obligation valid, and a counter-model of a part
    is a counter-model of the obligation. *)
Definition neq_split : Prop :=
  (forall ob, (forall p, In p (neq_parts ob) -> valid p) -> valid ob) /\
  (forall ob p ρ, In p (neq_parts ob) -> falsifies ρ p -> falsifies ρ ob).

Theorem neq_split_holds : neq_split.
Proof. split; [exact neq_parts_valid | exact neq_parts_falsify]. Qed.

(** The oracle that splits disequalities is sound over a sound one. *)
Definition neq_sound : Prop :=
  forall C (oracle : obligation -> verdict C), oracle_sound oracle -> oracle_sound (neq_oracle oracle).

Theorem neq_sound_holds : neq_sound.
Proof. intros C oracle Ho. exact (neq_oracle_sound oracle Ho). Qed.

(** The oracle with a table of lemmas is sound over a sound one, for
    every table: an entry carries the proof of its obligation. *)
Definition lemmas_sound : Prop :=
  forall C (oracle : obligation -> verdict C) T, oracle_sound oracle -> oracle_sound (lemma_oracle T oracle).

Theorem lemmas_sound_holds : lemmas_sound.
Proof. intros C oracle T Ho. exact (lemma_oracle_sound T oracle Ho). Qed.

(** The lemma of demonstration 3: every obligation of algorithm 1 for
    the loop of Examples/Mult.v is valid, the preservation [0 ≤ x + m]
    among them, outside the difference fragment. *)
Definition mult_lemma : Prop :=
  forall ob, In ob (vc_obligations (number mult_prog)) -> valid ob.

Theorem mult_lemma_holds : mult_lemma.
Proof. exact mult_valid. Qed.

(** The difference solver with the table of the lemma accepts the
    program of demonstration 3, and the program is accepted. *)
Definition mult_accepted : Prop :=
  accepted (check_program (lemma_oracle mult_table prove) mult_prog) = true /\
  vc_accepted number vc_obligations vc_mods_ok source_ok mult_prog.

Theorem mult_accepted_holds : mult_accepted.
Proof.
  assert (H : accepted (check_program (lemma_oracle mult_table prove) mult_prog) = true)
    by (vm_compute; reflexivity).
  split; [exact H | ].
  exact (check_program_accepted_holds _ _ mult_prog (lemma_oracle_sound mult_table prove prove_sound) H).
Qed.

(** *** The heap variant (stage 9) *)

From Hoare.Heap Require Import Syntax Typing Eval Wp Check.
From Hoare.Examples Require Import Pop.

(** What the check of a triple with a heap accepts with a sound oracle
    is typed by its own checker, and all its obligations are valid. *)
Definition heap_check_accepted : Prop :=
  forall C (oracle : obligation -> verdict C) H,
    oracle_sound oracle -> accepted (check_heap oracle H) = true ->
    ty_heap (hnumber H) = Ok tt /\ forall ob, In ob (heap_obligations (hnumber H)) -> valid ob.

Theorem heap_check_accepted_holds : heap_check_accepted.
Proof. intros C oracle H Ho Ha. exact (check_heap_valid oracle H Ho Ha). Qed.

(** The guarantee of algorithm 1 on the heap, against its own evaluator
    Heap/Eval.v: a typed triple whose obligations are valid runs from
    every admissible state of its precondition without [Stuck], into an
    admissible state of its postcondition.  A formula is read in a
    state by [hval]: [len a] is the length of the array at the address
    of [a].  The obligations know that two names at one address have one
    length only in the branches of the rule of [pop].  The variant has
    no loops and no calls, so the run has no fuel and ends: here the
    guarantee is total, not up to [Timeout] as on the main line. *)
Definition heap_sound : Prop :=
  forall H s, ty_heap (hnumber H) = Ok tt ->
    (forall ob, In ob (heap_obligations (hnumber H)) -> valid ob) ->
    hadm H s = true -> Forall (hsat s) (h_pre H) ->
    exists s', hrun (h_cmd H) s = HDone s' /\ hadm H s' = true /\ hsat s' (h_post H).

From Hoare.Heap Require Import Sound.

Theorem heap_sound_holds : heap_sound.
Proof. exact heap_guarantee. Qed.

(** Demonstration 2, accepted: with [a ≠ b], split by Oracle/Neq.v,
    the difference solver accepts the shortening through the second
    name, and the triple is accepted. *)
Definition pop_safe_accepted : Prop :=
  accepted (check_heap (neq_oracle prove) pop_safe) = true /\
  ty_heap (hnumber pop_safe) = Ok tt /\
  forall ob, In ob (heap_obligations (hnumber pop_safe)) -> valid ob.

Theorem pop_safe_accepted_holds : pop_safe_accepted.
Proof.
  assert (H : accepted (check_heap (neq_oracle prove) pop_safe) = true) by (vm_compute; reflexivity).
  split; [exact H | exact (check_heap_valid _ pop_safe (neq_oracle_sound prove prove_sound) H)].
Qed.

(** Demonstration 2, refuted: without [a ≠ b] the program is unsafe
    indeed, and the refutation is no artefact of the logic.  The state
    of the counter-model of the case [a = b] — one address, an array of
    one element — is admissible, satisfies the precondition, and its
    run is stuck on the bounds of the read. *)
Definition pop_alias_stuck : Prop :=
  exists s, hadm pop_alias s = true /\ Forall (hsat s) (h_pre pop_alias) /\
    hrun (h_cmd pop_alias) s = HStuck (SBounds [] 0%Z 0%Z).

Theorem pop_alias_stuck_holds : pop_alias_stuck.
Proof.
  exists (mkHState [("n", 0%Z); ("x", 0%Z); ("a", 0%Z); ("b", 0%Z)] [(0%Z, [0%Z])]).
  split; [reflexivity | split; [ | reflexivity]].
  assert (Hb : forallb (pevalb no_kappa (hval (mkHState [("n", 0%Z); ("x", 0%Z); ("a", 0%Z); ("b", 0%Z)] [(0%Z, [0%Z])])))
                 (h_pre pop_alias) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hb. apply Forall_forall. intros p Hp. apply pevalb_holds, Hb, Hp.
Qed.
