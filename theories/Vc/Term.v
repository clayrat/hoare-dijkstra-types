(** * Terms of commands in algorithm 1

    [wpTerm t k] evaluates the term [t] and hands its value, a term of
    the logic, to the continuation [k : term → wpf].  A term cannot be
    substituted as it stands: [a[i]] has no term in the logic of lengths.

    - a variable, a constant, [len a]: [k] gets the term itself;
    - [t₁ + t₂], [t₁ − t₂]: [t₁] first, then [t₂], and [k] gets the sum
      or the difference;
    - the read [r = a[t]]: [t] first, to [u]; the goal [0 ≤ u ∧ u < len a];
      then [∀r], and [k] gets [r].

    The goals of [wpTerm t] are the condition def(t) of the slide.  The
    value of a read is arbitrary but one: [r] is bound once, its name
    [rd.N] given by the numbering pass, and every use of the result
    denotes it.  The label of the goal of a read is that of the
    precondition of [get] in algorithm 2. *)

From Stdlib Require Import String List ZArith.
Import ListNotations.
From Liquid.Logic Require Import Formula Obligation.
From Liquid.Refine Require Import Wp(wpf(..)).
From Hoare.Lang Require Import Syntax.
From Hoare.While Require Import Syntax.

(** [0 ≤ u ∧ u < len a]. *)
Definition bounds (u : term) (a : string) : formula := FAnd (FLe (TConst 0) u) (FLt u (TLen a)).

Section Term.
  Variable scope : string.

  Fixpoint wpTerm (t : wterm) (k : term -> wpf) : wpf :=
    match t with
    | WVar x => k (TVar x)
    | WNum z => k (TConst z)
    | WAdd t1 t2 => wpTerm t1 (fun u1 => wpTerm t2 (fun u2 => k (TAdd u1 u2)))
    | WSub t1 t2 => wpTerm t1 (fun u1 => wpTerm t2 (fun u2 => k (TSub u1 u2)))
    | WLen a => k (TLen a)
    | WGet r a i =>
        wpTerm i (fun u => WAnd (WGoal (LPre scope (prim_name PGet) r) (bounds u a)) (WAll r (k (TVar r))))
    end.
End Term.
