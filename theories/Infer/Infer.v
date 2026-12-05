(** * Inference of loop invariants

    The scheme of Liquid/Infer.v of lecture 9 over algorithm 1 (plan,
    stage 7):

      the numbered program → the unknowns at the heads of the loops of
      the template → the obligations of algorithm 1 → [normalize] and
      the check of shape ([horn_of]) → [weaken] → the solution
      substituted into the invariants → [check_program] again.

    The obligations of algorithm 1 with an unknown in the invariant have
    the shape [horn_of] asks for once the conjunctions are split: the
    entry [φ ⊢ κ(…) ∧ R], the preservation [κ, R, b ⊢ κ(…)] with the
    terms of [wp] substituted into the arguments, the exit
    [φ, κ(…), ¬b ⊢ ψ] on the copies, and the goals of the body (bounds,
    [pop], calls) under [κ].  The pass Known may carry [κ] of a loop as
    a fact into R of a later one; it stays a whole conjunct.

    Before weakening, the structure of the program is checked by
    [program_ok] — conditions, the translation, [modifies] — on the
    program with every qualifier kept: the types and scopes of the
    translation do not depend on which qualifiers stay, as the
    qualifiers are over the integer state variables.  The qualifiers are
    checked by [kdecls_ok] of lecture 9.

    [Inferred] is returned only after [check_program] accepts the
    program with the solution ([infer_checked], by construction); the
    inferred program differs from the given one in its invariants only.
    The inference is therefore not in the trusted base, as in lecture 9.
    Otherwise the answer is a refutation, with the obligation and the
    counter-model; [Undecided], with the obligation the solver did not
    decide; or a failure of the input.  The trace of weakening comes with
    every answer.

    The recheck computes R from the program with the solution: a solved
    invariant mentions fewer variables than [κ(x₁, …, xₙ)], so a fact of
    an earlier loop may survive into R where [κ] did not.  The recheck
    decides all the same. *)

From Stdlib Require Import String List Bool.
Import ListNotations.
From Liquid.Common Require Import Result Traced.
From Liquid.Logic Require Import Formula Obligation.
From Liquid.Refine Require Import Check(accepted, all_proved).
From Liquid.Liquid Require Import Horn(horn_of).
From Liquid.Liquid Require Import Weaken(kdecl, solution, wevent, wfail(..), weaken, initial).
From Liquid.Liquid Require Import Template(kdecls_ok).
From Hoare.While Require Import Syntax Number.
From Hoare.Vc Require Import Check.
From Hoare.Infer Require Import LoopTemplate.

Local Open Scope string_scope.
Local Open Scope list_scope.

Inductive ianswer (C : Type) : Type :=
| Inferred (W : wprog) (sol : solution) (report : list (obligation * verdict C))
| IRefuted (ob : obligation) (m : cmodel)
| IUndecided (ob : obligation) (why : string)
| IFailed (why : string).

Arguments Inferred {C} _ _ _.
Arguments IRefuted {C} _ _.
Arguments IUndecided {C} _ _.
Arguments IFailed {C} _.

Section Infer.
  Context {C : Type} (oracle : obligation -> verdict C).

  (** The constraints of a program with unknowns. *)
  Definition infer_checks (Wk : wprog) (D : list kdecl) : result string (list Horn.horn) :=
    let* _ := require (kdecls_ok D) "the qualifiers: scope or sorts" in
    let* _ := program_ok (apply_prog D (initial D) Wk) in
    horn_of (vc_obligations Wk).

  Definition infer (W0 : wprog) (T : ltspec) : list wevent * ianswer C :=
    match instantiate (number W0) T with
    | Err why => ([], IFailed why)
    | Ok (Wk, D) =>
    match infer_checks Wk D with
    | Err why => ([], IFailed why)
    | Ok hs =>
        let (log, r) := run_traced (weaken oracle D hs) in
        match r with
        | Err (WRefuted ob m) => (log, IRefuted ob m)
        | Err (WUndecided ob why) => (log, IUndecided ob why)
        | Err (WUnknownKappa k) => (log, IFailed ("an unknown without qualifiers: " ++ k))
        | Err WOutOfFuel => (log, IFailed "out of fuel")
        | Ok sol =>
            let W' := apply_prog D sol Wk in
            match check_program oracle W' with
            | Ok rep => if all_proved rep then (log, Inferred W' sol rep)
                        else (log, IFailed "the recheck by algorithm 1 failed")
            | Err why => (log, IFailed why)
            end
        end
    end
    end.

  (** By construction: an inferred program is the given one with other
      invariants, and [check_program] accepts it. *)
  Theorem infer_checked : forall W0 T log W' sol rep,
    infer W0 T = (log, Inferred W' sol rep) ->
    erase_invs W' = erase_invs (number W0) /\ accepted (check_program oracle W') = true.
  Proof.
    intros W0 T log W' sol rep H. unfold infer in H.
    destruct (instantiate (number W0) T) as [[Wk D] | why0] eqn:Ei; [ | discriminate H].
    destruct (infer_checks Wk D) as [hs | why]; [ | discriminate H].
    destruct (run_traced (weaken oracle D hs)) as [log1 [sol1 | e]].
    2: { destruct e; discriminate H. }
    destruct (check_program oracle (apply_prog D sol1 Wk)) as [rep1 | why] eqn:Er; [ | discriminate H].
    destruct (all_proved rep1) eqn:Ea; [ | discriminate H].
    injection H as _ <- <- <-. split.
    - exact (erase_instantiate _ _ _ _ sol1 Ei).
    - unfold accepted. rewrite Er. exact Ea.
  Qed.
End Infer.
