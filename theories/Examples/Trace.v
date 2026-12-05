(** * Exercise 1 through both algorithms

    The command of exercise 1 against [1 ≤ y], Δ = [x, y : int]:

      x := x + 1; if 0 < x then y := x else y := 0

    [trace_of] of Vc/Check.v puts both algorithms side by side;
    Tests.v checks the trace of [ex1_prog [ex1_pre]], and demonstration 4
    of the plan will print it.

    Algorithm 1, [wp] of the main command:

      (0 < x + 1 ⇒ 1 ≤ x + 1) ∧ (¬(0 < x + 1) ⇒ 1 ≤ 0)

    Algorithm 2 on the translation

      let tmp.0 = read x; let tmp.1 = tmp.0 + 1; write x tmp.1;
      let tmp.2 = read x;
      if 0 < tmp.2 then let tmp.3 = read x; write y tmp.3; ret ()
                   else write y 0; ret ()

    the index of the client:

      ∀tmp.0. tmp.0 = x ⇒ ⊤ ∧ ∀tmp.1. tmp.1 = tmp.0 + 1 ⇒
        ∀tmp.2. tmp.2 = tmp.1 ⇒
          (0 < tmp.2 ⇒ ∀tmp.3. tmp.3 = tmp.1 ⇒ 1 ≤ tmp.3) ∧
          (¬(0 < tmp.2) ⇒ 1 ≤ 0)

    One obligation per branch on each side:

      Algorithm 1:  φ, 0 < x + 1 ⊢ 1 ≤ x + 1
                    φ, ¬(0 < x + 1) ⊢ 1 ≤ 0
      Algorithm 2:  φ, tmp.0 = x, tmp.1 = tmp.0 + 1, tmp.2 = tmp.1,
                       0 < tmp.2, tmp.3 = tmp.1 ⊢ 1 ≤ tmp.3
                    φ, tmp.0 = x, tmp.1 = tmp.0 + 1, tmp.2 = tmp.1,
                       ¬(0 < tmp.2) ⊢ 1 ≤ 0

    Algorithm 1 substitutes [x + 1] for [x] in both branches; algorithm 2
    names the value [tmp.1], the current value of [x] after the write,
    and every later read of [x] gives a name equal to it.  The goal [⊤]
    of [+] is dropped by [emit].  Under [0 ≤ x], the wp, both sides are
    proved; under [true] the branch [else] is refuted on both.  The
    translation is the one by hand of stage 2 in Tests.v, with [tmp.N]
    for [tN]. *)

From Stdlib Require Import String List ZArith.
Import ListNotations.
From Liquid.Logic Require Import Formula.
From Hoare.Lang Require Import Syntax.
From Hoare.While Require Import Syntax.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition dXY : senv := [("x", TyInt); ("y", TyInt)].

Definition ex1_post : formula := FLe (TConst 1) (TVar "y").

(** The wp of the command: [x + 1 > 0], that is [0 ≤ x]. *)
Definition ex1_pre : formula := FLe (TConst 0) (TVar "x").

Definition ex1_cmd : cmd :=
  CSeq (CAssign "x" (WAdd (WVar "x") (WNum 1)))
       (CIf (WLt (WNum 0) (WVar "x")) (CAssign "y" (WVar "x")) (CAssign "y" (WNum 0))).

Definition ex1_prog (φ : list formula) : wprog := mkWProg dXY [] φ ex1_cmd ex1_post.
