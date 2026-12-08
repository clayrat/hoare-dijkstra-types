(** * A procedure with a loop: ghost parameters

    The first check of the ghost parameters of loops (decision 9): a
    program through both generators at every pre- and postcondition
    φ, ψ of the main triple, as in the milestone.  Δ = [a : array,
    x : int], the procedure

      drain {⊤} … {len a = 0 ∧ x = old.x}, modifies {a}:
        while 0 < len a inv len a ≤ len old.a do pop a

    and the main command [call drain].  The numbering names the loop
    [cl.0] and [loop.0], the call [cl.1].  The pass Known starts from
    [len a = len old.a], [x = old.x] and keeps R = [x = old.x]: the loop
    changes only [a].  I mentions [old.a] and R [old.x], so the procedure
    of the loop gets the ghost parameters [gh.a], [gh.x]:

      loop.0 (gh.a, gh.x; {len a ≤ len gh.a ∧ x = gh.x},
                          {len a ≤ len gh.a ∧ ¬(0 < len a)}, {a}):
        let tmp.0 = read a; let tmp.1 = length(tmp.0);
        if 0 < tmp.1 then
          let tmp.2 = read a; let tmp.3 = pop(tmp.2); write a tmp.3;
          let cl.0 = loop.0(; gh.a, gh.x) in ret ()
        else ret ()
      drain:  let cl.0 = loop.0(; old.a, old.x) in ret ()

    The obligations, algorithm 1 on the left:

      the body of [drain], from len a = len old.a, x = old.x on the left:
        ⊢ len a ≤ len old.a ∧ x = old.x       ⊢ len a ≤ len a ∧ x = x
        (I ∧ ¬b)[cl.0.a/a] ⊢ Q[cl.0.a/a]      the same, a for old.a, x for old.x
      the body of the loop, from I, R, 0 < len a on the left, from
      I ∧ R over [gh] and the [let] names on the right:
        ⊢ 0 < len a                           ⊢ 0 < len tmp.2
        ⊢ len a − 1 ≤ len old.a               ⊢ len tmp.3 ≤ len gh.a ∧ x = gh.x
                                              the result after the call:
                                                its goal is a hypothesis
                                              the branch [else]:
                                                I ∧ R ∧ ¬b ⊢ I ∧ ¬b
      the main triple:
        φ, len cl.1.a = 0 ∧ x = x ⊢ ψ[cl.1.a/a]   the same

    Inside the loop algorithm 1 keeps [old.y], a free name of the triple
    of [drain], where algorithm 2 has [gh.y], a free name of the triple
    of [loop.0].  In the body of [drain] algorithm 1 assumes [y = old.y]
    on entry, and algorithm 2 puts [y] for [old.y].  A valuation of one
    side gives one of the other: [old.y] takes the value of [gh.y] or of
    [y], or [gh.y] that of [old.y], and the [let] names [tmp.N] the
    values of their terms.  This is the renaming of free names that the
    plan names for loops, with the invariant of the milestone for the
    rest.  The two obligations of algorithm 2 without a pair hold on
    their own.  The main command has no loop: its R would be computed
    from the unknown φ. *)

From Stdlib Require Import String List Bool ZArith Lia Setoid.
Import ListNotations.
From Liquid.Logic Require Import Formula Subst Obligation.
From Liquid.Refine Require Import Spec(scope_of, extend).
From Liquid.Refine Require Import Wp(emit).
From Hoare.Logic Require Import Wsem(vset_int, vset_len).
From Hoare.Lang Require Import Names Syntax Typing.
From Hoare.HoareTy Require Import Spec Gen Check.
From Hoare.While Require Import Syntax Number Translate.
From Hoare.Vc Require Import Check AgreeSpec Agree.

Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition drain_delta : senv := [("a", TyArr); ("x", TyInt)].

Definition drain_inv : formula := FLe (TLen "a") (TLen (old_name "a")).

Definition drain_proc : wproc :=
  mkProc "drain" [] (FAnd (FEq (TLen "a") (TConst 0)) (FEq (TVar "x") (TVar (old_name "x")))) ["a"]
    (CWhile "" "" (WLt (WNum 0) (WLen "a")) drain_inv (CPop "a")).

Definition procloop_prog (φ : list formula) (ψ : formula) : wprog :=
  mkWProg drain_delta [drain_proc] φ (CCall "" "drain") ψ.

Theorem procloop_agree : forall φ ψ,
  agree_at mods_ok prog_obligations client_obligations number translate vc_obligations vc_mods_ok source_ok
    (procloop_prog φ ψ).
Proof.
  intros φ ψ. unfold agree_at, procloop_prog, drain_proc, drain_inv. norm_obs.
  split; [ | reflexivity]. split.
  - intros (E1 & E2 & E3 & E4 & E5). conjs.
    + (* drain, the entry: old.y := y *)
      transfer E1.
      exists (vset_int (vset_len ρ "old.a" (vlen ρ "a")) "old.x" (vint ρ "x")).
      split; [nonneg Hl | split; [all_hold | cbn; lia]].
    + (* drain, the result *)
      transfer E2. hyps_of Hh.
      exists (vset_int (vset_len ρ "old.a" (vlen ρ "a")) "old.x" (vint ρ "x")).
      split; [nonneg Hl | split; [all_hold | cbn; lia]].
    + (* loop.0, pop: old.y := gh.y *)
      transfer E3. hyps_of Hh.
      exists (vset_int (vset_len ρ "old.a" (vlen ρ "gh.a")) "old.x" (vint ρ "gh.x")).
      split; [nonneg Hl | split; [all_hold | cbn; lia]].
    + (* loop.0, the recursive call: the preservation *)
      transfer E4. hyps_of Hh.
      exists (vset_int (vset_len ρ "old.a" (vlen ρ "gh.a")) "old.x" (vint ρ "gh.x")).
      split; [nonneg Hl | split; [all_hold | cbn; lia]].
    + (* loop.0, the result after the call *)
      direct.
    + (* loop.0, the branch else *)
      direct.
    + (* the main triple *)
      transfer E5. exists ρ. split; [exact Hl | split; [rewrite Forall_snoc; exact Hh | ]]. goal_subst Hψ.
  - intros (G1 & G2 & G3 & G4 & G5 & G6 & G7). conjs.
    + transfer G1. hyps_of Hh. exists ρ. split; [exact Hl | split; [all_hold | cbn; lia]].
    + transfer G2. hyps_of Hh. exists ρ. split; [exact Hl | split; [all_hold | cbn; lia]].
    + (* gh.y := old.y, the let names their values *)
      transfer G3. hyps_of Hh. pose proof (Hl "a").
      exists (vset_len (vset_int (vset_len (vset_int (vset_len ρ "gh.a" (vlen ρ "old.a")) "gh.x" (vint ρ "old.x"))
                "tmp.0" (vlen ρ "a")) "tmp.1" (vlen ρ "a")) "tmp.2" (vlen ρ "a")).
      split; [nonneg Hl | split; [all_hold | cbn; lia]].
    + transfer G4. hyps_of Hh. pose proof (Hl "a").
      exists (vset_len (vset_len (vset_int (vset_len (vset_int (vset_len ρ "gh.a" (vlen ρ "old.a")) "gh.x" (vint ρ "old.x"))
                "tmp.0" (vlen ρ "a")) "tmp.1" (vlen ρ "a")) "tmp.2" (vlen ρ "a")) "tmp.3" (vlen ρ "a" - 1)).
      split; [nonneg Hl | split; [all_hold | cbn; lia]].
    + transfer G7. exists ρ. split; [exact Hl | split; [rewrite Forall_snoc; exact Hh | ]]. goal_subst Hψ.
Qed.
