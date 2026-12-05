(** * Shortening through a second name

    Demonstration 2 and exercise 11: the example that closed lecture 9,
    over the heap variant (Heap/).  The integers are [n], [x], the
    address names [a], [b]:

      {0 < len a ∧ 0 < len b ∧ φ}  n := len a; pop b; x := a[n − 1]  {⊤}

    [pop b] shortens the array at the address of [b]; if [a] has the
    same address, [a[n − 1]] is out of bounds.  [a] is the one address
    name under [len] after [pop b], so the rule of [pop] has three
    branches, and with the goal of [pop] there are four obligations, the
    hypotheses after the precondition:

      the goal of pop     ⊢ 0 < len b
      a < b               ⊢ 0 ≤ len a − 1 ∧ len a − 1 < len a
      a = b, len a = len b ⊢ 0 ≤ len a − 1 ∧ len a − 1 < len b − 1
      b < a               ⊢ 0 ≤ len a − 1 ∧ len a − 1 < len a

    With φ = [a ≠ b] ([pop_safe]) the case a = b contradicts φ, but only
    once [a ≠ b] is split into [a < b] and [b < a] by Oracle/Neq.v: the
    difference solver alone drops it and answers [Unknown].  Without φ
    ([pop_alias]) the case a = b is refuted by one address with an array
    of one element, and the state made from the counter-model runs into
    [Stuck (SBounds [] 0 0)].  The answer on the board is exact: for two
    non-empty arrays the read is safe exactly when a ≠ b. *)

From Stdlib Require Import String List ZArith.
Import ListNotations.
From Liquid.Logic Require Import Formula.
From Hoare.While Require Import Syntax.
From Hoare.Heap Require Import Syntax.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition pop_cmd : cmd :=
  CSeq (CAssign "n" (WLen "a"))
    (CSeq (CPop "b") (CAssign "x" (WGet "" "a" (WSub (WVar "n") (WNum 1))))).

Definition nonempty : list formula := [FLt (TConst 0) (TLen "a"); FLt (TConst 0) (TLen "b")].

Definition pop_triple (φ : list formula) : htriple :=
  mkHTriple ["n"; "x"] ["a"; "b"] (app nonempty φ) pop_cmd ftrue.

Definition pop_safe : htriple := pop_triple [FNot (FEq (TVar "a") (TVar "b"))].

Definition pop_alias : htriple := pop_triple [].
