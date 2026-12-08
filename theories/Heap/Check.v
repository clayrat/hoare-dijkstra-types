(** * Algorithm 1 on the heap: the check

    [heap_obligations] flattens [hwp] of the command under the
    precondition against the postcondition, in the scope [client] of a
    main triple.  [check_heap] numbers the triple, checks it with
    Heap/Typing.v and judges every obligation by the oracle.  Over
    [neq_oracle] of Oracle/Neq.v a hypothesis [a ≠ b] is split into
    [a < b] and [b < a], as demonstration 2 needs.

    [check_heap_valid]: what a sound oracle accepts is typed and all its
    obligations are valid.  That such a triple then runs from every
    admissible state of its precondition without [Stuck], into an
    admissible state of its postcondition, is [heap_guarantee] of
    Heap/Sound.v ([heap_sound] of Contracts.v). *)

From Stdlib Require Import String List Bool.
Import ListNotations.
From Liquid.Common Require Import Result.
From Liquid.Logic Require Import Formula Obligation.
From Liquid.Refine Require Import Spec(extend).
From Liquid.Refine Require Import Wp(wpf(..), flatten).
From Liquid.Refine Require Import Check(judge, accepted, client_scope).
From Hoare.Logic Require Import Valid.
From Hoare.Heap Require Import Syntax Typing Wp.

Definition heap_obligations (H : htriple) : list obligation :=
  flatten (fold_left extend (h_pre H) []) (hwp client_scope (h_cmd H) (WGoal (LResult client_scope) (h_post H))).

Section Check.
  Context {C : Type} (oracle : obligation -> verdict C).

  Definition check_heap (H0 : htriple) : result string (list (obligation * verdict C)) :=
    let H := hnumber H0 in
    let* _ := ty_heap H in
    Ok (judge oracle (heap_obligations H)).
End Check.

Theorem check_heap_valid : forall {C} (oracle : obligation -> verdict C) H0,
  oracle_sound oracle -> accepted (check_heap oracle H0) = true ->
  ty_heap (hnumber H0) = Ok tt /\ forall ob, In ob (heap_obligations (hnumber H0)) -> valid ob.
Proof.
  intros C oracle H0 Ho H. unfold accepted, check_heap in H.
  destruct (ty_heap (hnumber H0)) as [[] | e]; [ | discriminate H]. cbn in H.
  split; [reflexivity | exact (judge_valid oracle _ Ho H)].
Qed.
