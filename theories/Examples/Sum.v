(** * The sum of an array, with the invariant given

    The first half of demonstration 1: the loop with its invariant
    written; stage 7 finds it.  Δ = [a : array, n, i, s : int]:

      {n = len a}
      i := 0; s := 0;
      while i < n inv 0 ≤ i ∧ i ≤ n do
        s := s + a[i]; i := i + 1
      {i = n}

    The numbering names the loop [cl.0], [loop.0] and the read [rd.0].
    The loop modifies [s] and [i]: of the facts [n = len a], [i = 0],
    [s = 0] before it, the pass Known keeps R = [n = len a].

    Algorithm 1, four obligations:

      entry          n = len a ⊢ (0 ≤ 0 ∧ 0 ≤ n) ∧ n = len a
      exit           n = len a, (0 ≤ cl.0.i ≤ n) ∧ ¬(cl.0.i < n) ⊢ cl.0.i = n
      the bound      I, n = len a, i < n ⊢ 0 ≤ i ∧ i < len a
      preservation   I, n = len a, i < n ⊢ 0 ≤ i + 1 ∧ i + 1 ≤ n

    The translation: the procedure [loop.0] with the contract
    ([], {I ∧ n = len a}, {I ∧ ¬(i < n)}, {s, i}), no ghost parameters
    (the main command has no [old]), and the body

      let tmp.0 = read i; let tmp.1 = read n;
      if tmp.0 < tmp.1 then
        let tmp.2 = read s; let tmp.3 = read i; let tmp.4 = read a;
        let rd.0 = get(tmp.4, tmp.3); let tmp.5 = tmp.2 + rd.0; write s tmp.5;
        let tmp.6 = read i; let tmp.7 = tmp.6 + 1; write i tmp.7;
        let cl.0 = loop.0() in ret ()
      else ret ()

    and the client [write i 0; write s 0; let cl.0 = loop.0() in ret ()].
    Algorithm 2 has six obligations: in [loop.0] the bound of [get], the
    precondition of the recursive call (the preservation, with R), the
    result after it — its goal is a hypothesis — and the result of the
    branch [else], I ∧ R ∧ ¬b ⊢ I ∧ ¬b; in the client the entry and the
    exit.  The last two of [loop.0] hold by construction; the other four
    are those of algorithm 1 under the names [tmp.N].

    Both algorithms accept the program.  Without [n = len a], R is empty
    and both refute the entry ([0 ≤ n]) and the bound: at [i = 0],
    [n = 1], [len a = 0] the invariant and [i < n] hold and the read is
    stuck. *)

From Stdlib Require Import String List ZArith.
Import ListNotations.
From Liquid.Logic Require Import Formula.
From Hoare.Lang Require Import Syntax.
From Liquid.Liquid Require Import Template(hole(..)).
From Hoare.While Require Import Syntax.
From Hoare.Infer Require Import LoopTemplate.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition dS : senv := [("a", TyArr); ("n", TyInt); ("i", TyInt); ("s", TyInt)].

Definition sum_inv : formula := FAnd (FLe (TConst 0) (TVar "i")) (FLe (TVar "i") (TVar "n")).

Definition sum_cmd_with (inv : formula) : cmd :=
  CSeq (CAssign "i" (WNum 0)) (CSeq (CAssign "s" (WNum 0))
    (CWhile "" "" (WLt (WVar "i") (WVar "n")) inv
       (CSeq (CAssign "s" (WAdd (WVar "s") (WGet "" "a" (WVar "i"))))
             (CAssign "i" (WAdd (WVar "i") (WNum 1)))))).

Definition sum_cmd : cmd := sum_cmd_with sum_inv.

Definition sum_pre : list formula := [FEq (TVar "n") (TLen "a")].

Definition sum_post : formula := FEq (TVar "i") (TVar "n").

Definition sum_prog (φ : list formula) : wprog := mkWProg dS [] φ sum_cmd sum_post.

(** ** The invariant found

    The second half of demonstration 1.  The invariant written is
    [true], or another fixed part, and the template puts an unknown
    [κ(n, i, s)] at the head of [loop.0], with the qualifiers of
    Liquid/Examples/Sum.v of lecture 9 over the integer state variables:

      Qκ = {0 ≤ i, i ≤ n, i < n, i = 0}

    Weakening, the constraints in the order of the obligations:

      round 1   the entry  n = len a ⊢ κ(n, 0, 0):   i < n removed (0 < n,
                                                      refuted at n = 0)
                the preservation  κ(n, i, s), n = len a, i < n
                  ⊢ κ(n, i + 1, s + rd.0):            i = 0 removed (i + 1 = 0,
                                                      refuted at i = 0, n = 1)
      round 2   nothing removed

    and the fixed goals, the bound of [a[i]] and the exit, hold under
    [0 ≤ i ∧ i ≤ n]: the invariant of the first half, which the recheck
    by [check_program] accepts.  [quals_no_lower] drops [0 ≤ i]: the
    abstraction is too coarse, and the bound [0 ≤ i] of the read is
    refuted.  With the fixed part [0 ≤ i] the same qualifiers suffice. *)

Definition sum_open (fixed : formula) : wprog := mkWProg dS [] sum_pre (sum_cmd_with fixed) sum_post.

Definition sum_quals : list formula :=
  [FLe (TConst 0) (TVar "i"); FLe (TVar "i") (TVar "n"); FLt (TVar "i") (TVar "n"); FEq (TVar "i") (TConst 0)].

Definition quals_no_lower : list formula := tl sum_quals.

Definition sum_template (quals : list formula) : ltspec := [("loop.0", mkHole "κ" quals)].
