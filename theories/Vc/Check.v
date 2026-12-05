(** * Algorithm 1: checking a program

    Three checks, on the pattern of algorithm 2:

    - [check_triple]: the obligations of [wp] of the main command under
      its precondition against its postcondition, with the triples of
      the bodies of its loops;
    - [check_procs]: the body of every procedure of the table by the same
      [wp], as the triple {P ∧ x̄ = old.x̄} body {Q}, with the bodies of
      its loops; for an array the equality is [len x = len old.x], there
      is no equality of arrays in the logic.  The hypotheses [x = old.x]
      give the postcondition the values on entry;
    - [check_program]: both, after the admissibility of the source
      program ([source_ok]) and the syntactic check of [modifies]: the
      [mod] of every body is within its X.

    The stable contexts R of the loops come from the pass Known, from the
    precondition of each triple: the main triple from φ, a procedure
    from P ∧ x̄ = old.x̄.

    [source_ok] is the one predicate of admissibility of a source
    program: the procedures of the table have distinct names of user
    mode, every [call] names one of them, every invariant is over its
    source scope, no condition reads an array, the translation is typed
    — the checker of stage 1 in translation mode on the translated
    program and client — and its contracts are scoped.  The checker uses
    it
    ([program_ok]), and so do the statements of Contracts.v about a
    source program ([vc_accepted], [agree_at], [known_conditional]),
    through a variable of their interface: a check added here reaches
    both.  None of it is an obligation:

    - the guarantee of stage 4 needs a typed program, and no obligation
      speaks of types: [x := z] with an undeclared [z] and the goal
      [true] has no obligation at all, and its run is stuck on the read
      of [z];
    - [wp] reads a condition as a formula, which has no reads: for
      [if a[0] = 0 then skip else skip] algorithm 1 has no obligation,
      while the translation reads [a[0]] with the goal of its bounds, and
      the run on an empty [a] is stuck;
    - the names of the table and the targets of [call] are checked on
      the source table, before the translation adds the procedures of
      the loops: the checker of the translation, in translation mode,
      knows [loop.j], so [while 0 < 0 inv true do skip; call loop.0]
      would call the procedure of the loop there, while [wp] knows only
      the table and gives the call the goal [false];
    - an invariant is checked against its scope in the source — Δ, and
      [old.x] inside a procedure — not only as the contract of its loop
      procedure, whose scope also has the ghost parameters [gh.y]: in a
      procedure [while 0 < 0 inv x = gh.x do skip], Known keeps
      [x = old.x], the loop gets the ghost parameter [gh.x], which binds
      the name written in the source, and algorithm 2 proves what
      algorithm 1 refutes.

    Every check runs on the numbered program, so the names of reads and
    copies are those of the translation.

    [trace_of] puts both algorithms side by side on one program: the
    numbered program, its translation, the nested formulas of the main
    command — [wp] of algorithm 1 and the index of the translated client
    of algorithm 2 — and the flat obligations of the whole program on
    both sides, those of algorithm 2 being [trans_obligations].

    [check_program_valid]: what a sound oracle accepts is admissible,
    passed [modifies], and all its obligations are valid. *)

From Stdlib Require Import String List Bool.
Import ListNotations.
From Liquid.Common Require Import Result.
From Liquid.Logic Require Import Formula Obligation.
From Liquid.Lang Require Import Typing(distinct).
From Liquid.Refine Require Import Spec(extend, scope_of).
From Liquid.Refine Require Import Wp(wpf(..), flatten).
From Liquid.Refine Require Import Check(judge, accepted, client_scope).
From Hoare.Logic Require Import Valid.
From Hoare.Lang Require Import Names Syntax Typing.
From Hoare.HoareTy Require Import Spec.
From Hoare.HoareTy Require Import Check(prog_obligations, client_obligations).
From Hoare.HoareTy Require Import Index(windex).
From Hoare.While Require Import Syntax Mod Known Number Translate.
From Hoare.Vc Require Import Wp.

Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** The obligations *)

(** A triple {φ} c {ψ} with scope [scope] and the bodies of its loops. *)
Definition triple_vcs (W : wprog) (Rs : rtable) (with_R : bool) (scope : string)
  (φ : list formula) (c : cmd) (ψ : formula) : list obligation :=
  flatten (fold_left extend φ []) (wp (w_procs W) (w_delta W) Rs with_R scope c (WGoal (LResult scope) ψ))
    ++ loop_obligations (w_procs W) (w_delta W) Rs with_R c.

Definition triple_obligations_with (with_R : bool) (W : wprog) : list obligation :=
  triple_vcs W (main_Rs W) with_R client_scope (w_pre W) (w_main W) (w_post W).

Definition proc_obligations_with (with_R : bool) (W : wprog) (pr : wproc) : list obligation :=
  triple_vcs W (proc_Rs W pr) with_R (pr_name pr) (proc_pre W pr) (pr_body pr) (pr_post pr).

Definition procs_obligations_with (with_R : bool) (W : wprog) : list obligation :=
  flat_map (proc_obligations_with with_R W) (w_procs W).

(** The procedures first, as [prog_obligations] before
    [client_obligations] in the agreement. *)
Definition vc_obligations_with (with_R : bool) (W : wprog) : list obligation :=
  procs_obligations_with with_R W ++ triple_obligations_with with_R W.

(** The checks: the goal on entry to a loop is I ∧ R. *)
Definition triple_obligations : wprog -> list obligation := triple_obligations_with true.
Definition procs_obligations : wprog -> list obligation := procs_obligations_with true.
Definition vc_obligations : wprog -> list obligation := vc_obligations_with true.

(** The obligations of algorithm 2 on the translation, in the same
    order: the procedures, those of loops included, then the client. *)
Definition trans_obligations (W : wprog) : list obligation :=
  let '(Sp, P, cl) := translate W in
  prog_obligations (w_delta W) Sp P ++ client_obligations (w_delta W) Sp P cl.

Definition vc_mods_ok (W : wprog) : bool :=
  forallb (fun pr => subset (wmod (w_procs W) (pr_body pr)) (pr_mod pr)) (w_procs W).

(** ** Conditions *)

Fixpoint conds_pure (c : cmd) : bool :=
  match c with
  | CIf b c1 c2 => cond_pure b && conds_pure c1 && conds_pure c2
  | CWhile _ _ b _ body => cond_pure b && conds_pure body
  | CSeq c1 c2 => conds_pure c1 && conds_pure c2
  | CSkip | CAssign _ _ | CSet _ _ _ | CPop _ | CCall _ _ => true
  end.

Definition prog_all (f : cmd -> bool) (W : wprog) : bool :=
  forallb (fun pr => f (pr_body pr)) (w_procs W) && f (w_main W).

(** ** The source table *)

(** The procedures of the table have distinct names of user mode:
    plain, not reserved, never [loop.j]. *)
Definition procs_named (W : wprog) : bool :=
  distinct (map pr_name (w_procs W)) && forallb (fun pr => proc_ok MUser (pr_name pr)) (w_procs W).

(** The targets of [call] in [c] that are not in [ps]. *)
Fixpoint undeclared (ps : list string) (c : cmd) : list string :=
  match c with
  | CCall _ p => if memb p ps then [] else [p]
  | CSeq c1 c2 | CIf _ c1 c2 => undeclared ps c1 ++ undeclared ps c2
  | CWhile _ _ _ _ body => undeclared ps body
  | CSkip | CAssign _ _ | CSet _ _ _ | CPop _ => []
  end.

(** The targets of [call] in the bodies and the main command that are
    not procedures of the table. *)
Definition undeclared_calls (W : wprog) : list string :=
  let ps := map pr_name (w_procs W) in
  flat_map (fun pr => undeclared ps (pr_body pr)) (w_procs W) ++ undeclared ps (w_main W).

(** ** The scopes of the invariants *)

(** The invariants of [c] are over [ctx], with its sorts and without
    unknowns.  An invariant becomes the contract of the procedure of its
    loop, whose scope also has the ghost parameters [gh.y] of the loop:
    the check of the translation alone lets a name [gh.y] written in the
    source be bound by one.  The contracts of the procedures and the main
    triple keep their formulas and their scopes in the translation, so
    its check is theirs. *)
Definition invs_scoped (ctx : list (string * ty)) (c : cmd) : bool :=
  forallb (formula_ok [] (scope_of ctx)) (invs c).

(** The source scope of an invariant: the state variables of Δ, inside a
    procedure also [old.x] for every [x] of Δ.  The main command has no
    [old]. *)
Definition prog_invs_scoped (W : wprog) : bool :=
  let Δ := w_delta W in
  forallb (fun pr => invs_scoped (Δ ++ old_ctx Δ) (pr_body pr)) (w_procs W) && invs_scoped Δ (w_main W).

(** ** The checks *)

(** The types of the translation in translation mode and the scopes of
    its contracts. *)
Definition translation_ok (W : wprog) : result string unit :=
  let '(Sp, P, cl) := translate W in
  let* _ := ty_prog MTrans (w_delta W) Sp P in
  let* _ := ty_client MTrans (w_delta W) Sp P cl in
  require (spec_ok (w_delta W) Sp P) "the contracts: scope or sorts".

(** The admissibility of a source program: the names of the table, the
    calls, the scopes of the invariants, conditions without reads, the
    translation.  The errors of the first two are those of the checker
    of the translation. *)
Definition source_ok (W : wprog) : result string unit :=
  let* _ := require (procs_named W) "function names" in
  let* _ := match undeclared_calls W with
            | [] => Ok tt
            | p :: _ => Err ("unknown function " ++ p)%string
            end in
  let* _ := require (prog_invs_scoped W) "an invariant: scope or sorts" in
  let* _ := require (prog_all conds_pure W) "a read in a condition" in
  translation_ok W.

(** Everything but the obligations: admissibility, [modifies]. *)
Definition program_ok (W : wprog) : result string unit :=
  let* _ := source_ok W in
  require (vc_mods_ok W) "modifies".

Section Check.
  Context {C : Type} (oracle : obligation -> verdict C).

  Definition check_triple (W0 : wprog) : list (obligation * verdict C) :=
    judge oracle (triple_obligations (number W0)).

  Definition check_procs (W0 : wprog) : list (obligation * verdict C) :=
    judge oracle (procs_obligations (number W0)).

  Definition check_program (W0 : wprog) : result string (list (obligation * verdict C)) :=
    let W := number W0 in
    let* _ := program_ok W in
    Ok (judge oracle (vc_obligations W)).
End Check.

(** ** Both algorithms side by side *)

Record trace : Type := mkTrace {
  trace_prog : wprog;                 (** the numbered program *)
  trace_spec : hspec;                 (** the translation: contracts, *)
  trace_procs : prog;                 (** procedures, *)
  trace_client : client;              (** client *)
  trace_wp : wpf;                     (** [wp] of the main command *)
  trace_index : wpf;                  (** the index of the translated client *)
  trace_vcs : list obligation;        (** algorithm 1, the whole program *)
  trace_obs : list obligation         (** algorithm 2, the whole translation *)
}.

Definition trace_of (W0 : wprog) : trace :=
  let W := number W0 in
  let '(Sp, P, cl) := translate W in
  mkTrace W Sp P cl
    (wp (w_procs W) (w_delta W) (main_Rs W) true client_scope (w_main W) (WGoal (LResult client_scope) (w_post W)))
    (windex P Sp (w_delta W) client_scope [] [] (cl_body cl) (cl_post cl))
    (vc_obligations W) (trans_obligations W).

(** ** What is accepted is valid *)

Lemma translation_ok_parts : forall W, translation_ok W = Ok tt ->
  let '(Sp, P, cl) := translate W in
  typed_prog MTrans (w_delta W) Sp P = true /\ typed_client MTrans (w_delta W) Sp P cl = true /\
  spec_ok (w_delta W) Sp P = true.
Proof.
  intros W H. unfold translation_ok in H. destruct (translate W) as [[Sp P] cl].
  unfold typed_prog, typed_client.
  destruct (ty_prog MTrans (w_delta W) Sp P) as [[] | e]; [ | discriminate H]. cbn in H.
  destruct (ty_client MTrans (w_delta W) Sp P cl) as [T | e]; [ | discriminate H]. cbn in H.
  destruct (spec_ok (w_delta W) Sp P); [ | discriminate H]. auto.
Qed.

(** What [source_ok] gives: the names of the table, the calls declared,
    the invariants in their scopes, conditions without reads, the
    translation typed, its contracts scoped. *)
Lemma source_ok_parts : forall W, source_ok W = Ok tt ->
  procs_named W = true /\ undeclared_calls W = [] /\ prog_invs_scoped W = true /\
  prog_all conds_pure W = true /\
  let '(Sp, P, cl) := translate W in
  typed_prog MTrans (w_delta W) Sp P = true /\ typed_client MTrans (w_delta W) Sp P cl = true /\
  spec_ok (w_delta W) Sp P = true.
Proof.
  intros W H. unfold source_ok in H.
  destruct (procs_named W); [ | discriminate H]. cbn -[undeclared_calls prog_invs_scoped prog_all translation_ok] in H.
  destruct (undeclared_calls W) as [| p ps]; [ | discriminate H].
  cbn -[prog_invs_scoped prog_all translation_ok] in H.
  destruct (prog_invs_scoped W); [ | discriminate H]. cbn -[prog_all translation_ok] in H.
  destruct (prog_all conds_pure W); [ | discriminate H]. cbn -[translation_ok] in H.
  do 4 (split; [reflexivity | ]). exact (translation_ok_parts W H).
Qed.

Theorem check_program_valid : forall {C} (oracle : obligation -> verdict C) W0,
  oracle_sound oracle -> accepted (check_program oracle W0) = true ->
  let W := number W0 in
  source_ok W = Ok tt /\ vc_mods_ok W = true /\ forall ob, In ob (vc_obligations W) -> valid ob.
Proof.
  intros C oracle W0 Ho H W. unfold accepted, check_program, program_ok in H. fold W in H.
  destruct (source_ok W) as [[] | e]; [ | discriminate H]. cbn -[vc_mods_ok judge] in H.
  destruct (vc_mods_ok W); [ | discriminate H]. cbn in H.
  split; [reflexivity | split; [reflexivity | exact (judge_valid oracle _ Ho H)]].
Qed.
