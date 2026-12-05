(** * A loop whose wp is not linear

    Demonstration 3, with exercise 4 of the lecture.  Δ = [n, i, x, m :
    int]:

      {0 ≤ m ∧ 0 ≤ x}
      while i < n inv 0 ≤ m ∧ 0 ≤ x do
        x := x + m; i := i + 1
      {0 ≤ x}

    After the loop [x] is its value before plus [m] times the number of
    rounds: the wp is a product, out of linear arithmetic, and the
    invariant is given.  Known keeps R = [0 ≤ m]: the loop changes [x]
    and [i].  Algorithm 1 has three obligations:

      the entry         0 ≤ m, 0 ≤ x ⊢ (0 ≤ m ∧ 0 ≤ x) ∧ 0 ≤ m
      the exit          0 ≤ m, 0 ≤ x, (0 ≤ m ∧ 0 ≤ cl.0.x) ∧ ¬(cl.0.i < n)
                          ⊢ 0 ≤ cl.0.x
      the preservation  0 ≤ m ∧ 0 ≤ x, 0 ≤ m, i < n ⊢ 0 ≤ m ∧ 0 ≤ x + m

    The difference solver proves the first two and answers [Unknown] on
    the third: [x + m] is a sum of two variables, outside the
    difference fragment.  [mult_valid] proves all three by [lia] on the
    semantics; [mult_table] makes them entries of a table of lemmas, and
    the oracle of Oracle/Lemmas.v over [prove] accepts the program, with
    the mark of the lemma on the preservation alone: the solver comes
    first, and the other two keep its certificates. *)

From Stdlib Require Import String List ZArith Lia.
Import ListNotations.
From Liquid.Logic Require Import Formula Obligation.
From Hoare.Lang Require Import Syntax.
From Hoare.While Require Import Syntax Number.
From Hoare.Vc Require Import Check.
From Hoare.Oracle Require Import Lemmas.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition dM : senv := [("n", TyInt); ("i", TyInt); ("x", TyInt); ("m", TyInt)].

Definition mult_inv : formula := FAnd (FLe (TConst 0) (TVar "m")) (FLe (TConst 0) (TVar "x")).

Definition mult_cmd : cmd :=
  CWhile "" "" (WLt (WVar "i") (WVar "n")) mult_inv
    (CSeq (CAssign "x" (WAdd (WVar "x") (WVar "m"))) (CAssign "i" (WAdd (WVar "i") (WNum 1)))).

Definition mult_pre : list formula := [FLe (TConst 0) (TVar "m"); FLe (TConst 0) (TVar "x")].

Definition mult_prog : wprog := mkWProg dM [] mult_pre mult_cmd (FLe (TConst 0) (TVar "x")).

Definition mult_obligations : list obligation := vc_obligations (number mult_prog).

(** The lemma of demonstration 3: the obligations as generated, by
    [lia]. *)
Theorem mult_valid : forall ob, In ob mult_obligations -> valid ob.
Proof. intros ob H. unfold mult_obligations in H. lia_obligations H. Qed.

Definition mult_table : list lemma_entry := table_of "mult_valid" mult_obligations mult_valid.
