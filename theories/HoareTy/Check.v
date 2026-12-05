(** * Algorithm 2: checking Hoare contracts

    - [fun_obligations] checks a body under the precondition of its
      contract against the postcondition, from the identity μ: [x] is the
      value of [x] on entry, and the ghost parameters are free names, as
      the parameters are;
    - [prog_obligations] gathers those of every procedure; a call is read
      by the contract of the callee whatever body is checked, so
      recursion, and the procedures of loops, need no code of their own;
    - [client_obligations] checks an expression under [φ] against [ψ],
      both over the state;
    - [check_prog] checks the base types in a mode of the checker, the
      scopes and sorts of the contracts and [modifies], then judges
      every obligation by the oracle; [check_client] the same with the
      client in place of the procedures.

    The answer is the complete list of obligations with the verdicts, as
    in lecture 9, and a program is accepted when every verdict is
    [Proved].  There is no switch of the rule of calls.

    [check_prog_valid] and [check_client_valid]: what a sound oracle
    accepts is accepted in the sense of Contracts.v, that is, checked
    and with every obligation valid, by [judge_valid] of Logic/Valid.v. *)

From Stdlib Require Import String List Bool.
Import ListNotations.
From Liquid.Common Require Import Result.
From Liquid.Logic Require Import Formula Obligation.
From Liquid.Refine Require Import Spec(extend).
From Liquid.Refine Require Import Check(judge, accepted, client_scope).
From Hoare.Logic Require Import Valid.
From Hoare.Lang Require Import Names Syntax Typing.
From Hoare.HoareTy Require Import Spec Gen.

Local Open Scope string_scope.

(** The hypotheses of a body: the conjuncts of the precondition. *)
Definition pre_hyps (c : hcontract) : list formula := fold_left extend (hc_pre c) [].

Definition fun_obligations (Δ : senv) (Sp : hspec) (P : prog) (fd : fundef) : list obligation :=
  let c := hcontract_of Sp (fd_name fd) in
  gen P Sp Δ (fd_name fd) (fd_params fd) [] (pre_hyps c) (fd_body fd) (hc_post c).

Definition prog_obligations (Δ : senv) (Sp : hspec) (P : prog) : list obligation :=
  flat_map (fun_obligations Δ Sp P) P.

Definition client_obligations (Δ : senv) (Sp : hspec) (P : prog) (cl : client) : list obligation :=
  gen P Sp Δ client_scope [] [] (fold_left extend (cl_pre cl) []) (cl_body cl) (cl_post cl).

Section Check.
  Context {C : Type} (oracle : obligation -> verdict C).

  (** Types, scopes and sorts, [modifies]: no obligations. *)
  Definition prog_ok (m : mode) (Δ : senv) (Sp : hspec) (P : prog) : result string unit :=
    let* _ := ty_prog m Δ Sp P in
    let* _ := require (spec_ok Δ Sp P) "the contracts: scope or sorts" in
    require (mods_ok Sp P) "modifies".

  Definition check_fun (Δ : senv) (Sp : hspec) (P : prog) (fd : fundef) : list (obligation * verdict C) :=
    judge oracle (fun_obligations Δ Sp P fd).

  Definition check_prog (m : mode) (Δ : senv) (Sp : hspec) (P : prog)
    : result string (list (obligation * verdict C)) :=
    let* _ := prog_ok m Δ Sp P in
    Ok (judge oracle (prog_obligations Δ Sp P)).

  Definition check_client (m : mode) (Δ : senv) (Sp : hspec) (P : prog) (cl : client)
    : result string (list (obligation * verdict C)) :=
    let* _ := prog_ok m Δ Sp P in
    let* _ := ty_client m Δ Sp P cl in
    Ok (judge oracle (client_obligations Δ Sp P cl)).
End Check.

(** ** What is accepted is valid *)

Lemma prog_ok_parts : forall m Δ Sp P, prog_ok m Δ Sp P = Ok tt ->
  ty_prog m Δ Sp P = Ok tt /\ spec_ok Δ Sp P = true /\ mods_ok Sp P = true.
Proof.
  intros m Δ Sp P H. unfold prog_ok in H.
  destruct (ty_prog m Δ Sp P) as [[] | e]; [ | discriminate H]. cbn in H.
  destruct (spec_ok Δ Sp P); [ | discriminate H]. cbn in H.
  destruct (mods_ok Sp P); [ | discriminate H]. auto.
Qed.

Theorem check_prog_valid : forall {C} (oracle : obligation -> verdict C) m Δ Sp P,
  oracle_sound oracle -> accepted (check_prog oracle m Δ Sp P) = true ->
  ty_prog m Δ Sp P = Ok tt /\ spec_ok Δ Sp P = true /\ mods_ok Sp P = true /\
  forall ob, In ob (prog_obligations Δ Sp P) -> valid ob.
Proof.
  intros C oracle m Δ Sp P Ho H. unfold accepted, check_prog in H.
  destruct (prog_ok m Δ Sp P) as [[] | e] eqn:E; [ | discriminate H]. cbn in H.
  destruct (prog_ok_parts m Δ Sp P E) as (H1 & H2 & H3).
  repeat split; auto. exact (judge_valid oracle _ Ho H).
Qed.

Theorem check_client_valid : forall {C} (oracle : obligation -> verdict C) m Δ Sp P cl,
  oracle_sound oracle -> accepted (check_client oracle m Δ Sp P cl) = true ->
  (exists T, ty_client m Δ Sp P cl = Ok T) /\ forall ob, In ob (client_obligations Δ Sp P cl) -> valid ob.
Proof.
  intros C oracle m Δ Sp P cl Ho H. unfold accepted, check_client in H.
  destruct (prog_ok m Δ Sp P) as [[] | e]; [ | discriminate H]. cbn in H.
  destruct (ty_client m Δ Sp P cl) as [T | e]; [ | discriminate H]. cbn in H.
  split; [eauto | exact (judge_valid oracle _ Ho H)].
Qed.
