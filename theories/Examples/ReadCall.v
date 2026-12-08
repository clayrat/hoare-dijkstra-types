(** * The milestone of agreement: a read and a call

    Two programs through both generators, at every pre- and
    postcondition φ, ψ of the main triple (plan, order of work, step 3).
    At a fixed ψ it would be enough to check two true sets; at every ψ
    the proof goes through the invariant of the [let] names.

    The read, Δ = [a : array, x, y : int]:

      x := a[0]; y := x − x

    numbered [x := rd.0 = a[0]] and translated to

      let tmp.0 = read a; let rd.0 = get(tmp.0, 0); write x rd.0;
      let tmp.1 = read x; let tmp.2 = read x; let tmp.3 = tmp.1 − tmp.2;
      write y tmp.3; ret ()

    Algorithm 1:  φ ⊢ 0 ≤ 0 ∧ 0 < len a
                  φ ⊢ ψ[x − x / y][rd.0 / x]
    Algorithm 2:  φ, len tmp.0 = len a ⊢ 0 ≤ 0 ∧ 0 < len tmp.0
                  φ, len tmp.0 = len a, tmp.1 = rd.0, tmp.2 = rd.0,
                     tmp.3 = tmp.1 − tmp.2 ⊢ ψ[rd.0 / x, tmp.3 / y]

    The result of the read is one name [rd.0] in both; the hypotheses of
    algorithm 2 give [tmp.3] the value of [rd.0 − rd.0], the term that
    algorithm 1 put in place of [y].

    The call, Δ = [a : array, x : int], the main command [call p] with
    the body of [p] being [pop a], [modifies {a}], under two contracts:
    {0 < len a} p {len a = len old.a − 1} ([p_pop]) and {⊤} p {⊤}
    ([p_true]).  The main triple, numbered [call cl.0 p]:

      Algorithm 1:  φ ⊢ P
                    φ, Q[cl.0.a / a, a / old.a, x / old.x] ⊢ ψ[cl.0.a / a]
      Algorithm 2:  the same hypotheses and the precondition; the goal
                    ψ[cl.0.a / a, x / x, a / old.a, x / old.x]

    and the body of [p] under [p_pop]:

      Algorithm 1:  0 < len a, len a = len old.a, x = old.x ⊢ 0 < len a
                    0 < len a, len a = len old.a, x = old.x
                      ⊢ len a − 1 = len old.a − 1
      Algorithm 2:  0 < len a, len tmp.0 = len a ⊢ 0 < len tmp.0
                    0 < len a, len tmp.0 = len a, len tmp.1 = len tmp.0 − 1
                      ⊢ len tmp.1 = len a − 1

    Algorithm 1 assumes [x = old.x] on entry and keeps [old.x] in the
    goal; algorithm 2 puts [x] in place of [old.x].  A valuation of one
    side gives one of the other by setting [old.x] to [x], or the [let]
    names [tmp.N] to the values of their terms.  Under [p_true] the body
    has the single obligation of [pop] on each side, refuted on both,
    and the main triple has the single goal ψ.

    The obligations correspond one to one in both examples, but in
    general only the sets agree.  After [pop a] algorithm 1 has no
    hypothesis [0 < len a]: where the hypotheses allow [len a = 0], its
    goal after the [pop] speaks of the length −1, which no valuation of
    algorithm 2 gives, as [len tmp.1 = len tmp.0 − 1] forces
    [len tmp.0 ≥ 1].  There the goal [0 < len a] before it is false on
    both sides, so neither set is valid. *)

From Stdlib Require Import String List Bool ZArith Lia Setoid.
Import ListNotations.
From Liquid.Logic Require Import Formula Subst Obligation.
From Liquid.Refine Require Import Spec(scope_of, extend).
From Liquid.Refine Require Import Wp(emit).
From Hoare.Logic Require Import Wsem(vset_int, vset_len, vset_int_nonneg, vset_len_nonneg).
From Hoare.Lang Require Import Names Syntax Typing.
From Hoare.HoareTy Require Import Spec Gen Check.
From Hoare.While Require Import Syntax Number Translate.
From Hoare.Vc Require Import Check AgreeSpec Agree.

Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(** ** The read *)

Definition read_delta : senv := [("a", TyArr); ("x", TyInt); ("y", TyInt)].

Definition read_cmd : cmd :=
  CSeq (CAssign "x" (WGet "" "a" (WNum 0))) (CAssign "y" (WSub (WVar "x") (WVar "x"))).

Definition read_prog (φ : list formula) (ψ : formula) : wprog := mkWProg read_delta [] φ read_cmd ψ.

Theorem read_agree : forall φ ψ,
  agree_at mods_ok prog_obligations client_obligations number translate vc_obligations vc_mods_ok source_ok
    (read_prog φ ψ).
Proof.
  intros φ ψ. unfold agree_at. norm_obs.
  split; [ | reflexivity]. split.
  - intros [Ha Hb]. split.
    + transfer Ha. exists ρ. destruct Hh as [Hφρ H0]. cbn in H0.
      split; [exact Hl | split; [exact Hφρ | ]]. cbn. lia.
    + transfer Hb. exists ρ. destruct Hh as ((((Hφρ & H0) & H1) & H2) & H3). cbn in H0, H1, H2, H3.
      split; [exact Hl | split; [exact Hφρ | ]]. goal_subst Hψ.
  - intros [Ha Hb]. split.
    + transfer Ha. exists (vset_len ρ "tmp.0" (vlen ρ "a")).
      split; [apply vset_len_nonneg; [exact Hl | apply Hl] | split].
      * rewrite Forall_snoc.
        split; [apply (pre_agree read_delta φ ρ); [exact Hφ | agree_tac | exact Hh] | cbn; reflexivity].
      * cbn. lia.
    + transfer Hb.
      exists (vset_int (vset_int (vset_int (vset_len ρ "tmp.0" (vlen ρ "a")) "tmp.1" (vint ρ "rd.0"))
                "tmp.2" (vint ρ "rd.0")) "tmp.3" 0).
      split; [repeat apply vset_int_nonneg; apply vset_len_nonneg; [exact Hl | apply Hl] | split].
      * rewrite !Forall_snoc.
        repeat split; [apply (pre_agree read_delta φ ρ); [exact Hφ | agree_tac | exact Hh] | cbn; lia ..].
      * goal_subst Hψ.
Qed.

(** ** The call *)

Definition call_delta : senv := [("a", TyArr); ("x", TyInt)].

Definition p_pop : wproc :=
  mkProc "p" [FLt (TConst 0) (TLen "a")] (FEq (TLen "a") (TSub (TLen (old_name "a")) (TConst 1))) ["a"]
    (CPop "a").

Definition p_true : wproc := mkProc "p" [] ftrue ["a"] (CPop "a").

Definition call_prog (pr : wproc) (φ : list formula) (ψ : formula) : wprog :=
  mkWProg call_delta [pr] φ (CCall "" "p") ψ.

Theorem call_pop_agree : forall φ ψ,
  agree_at mods_ok prog_obligations client_obligations number translate vc_obligations vc_mods_ok source_ok
    (call_prog p_pop φ ψ).
Proof.
  intros φ ψ. unfold agree_at. norm_obs.
  split; [ | reflexivity]. split.
  - intros (Hc & Hd & Ha & Hb). split; [ | split; [ | split]].
    + transfer Hc. hyps_of Hh. destruct Hh as (H0 & H1 & _).
      exists (vset_int (vset_len ρ "old.a" (vlen ρ "a")) "old.x" (vint ρ "x")).
      split; [apply vset_int_nonneg, vset_len_nonneg; [exact Hl | apply Hl] | split].
      * repeat constructor; cbn; lia.
      * cbn. lia.
    + transfer Hd. hyps_of Hh. destruct Hh as (H0 & H1 & H2 & _).
      exists (vset_int (vset_len ρ "old.a" (vlen ρ "a")) "old.x" (vint ρ "x")).
      split; [apply vset_int_nonneg, vset_len_nonneg; [exact Hl | apply Hl] | split].
      * repeat constructor; cbn; lia.
      * cbn. lia.
    + exact Ha.
    + transfer Hb. exists ρ. split; [exact Hl | split; [rewrite Forall_snoc; exact Hh | ]]. goal_subst Hψ.
  - intros (Hc & Hd & Ha & Hb). split; [ | split; [ | split]].
    + transfer Hc. hyps_of Hh. destruct Hh as (H0 & H1 & H2 & _).
      exists (vset_len ρ "tmp.0" (vlen ρ "a")).
      split; [apply vset_len_nonneg; [exact Hl | apply Hl] | split].
      * repeat constructor; cbn; lia.
      * cbn. lia.
    + transfer Hd. hyps_of Hh. destruct Hh as (H0 & H1 & H2 & _).
      exists (vset_len (vset_len ρ "tmp.0" (vlen ρ "a")) "tmp.1" (vlen ρ "a" - 1)).
      split; [apply vset_len_nonneg; [apply vset_len_nonneg; [exact Hl | apply Hl] | lia] | split].
      * repeat constructor; cbn; lia.
      * cbn. lia.
    + exact Ha.
    + transfer Hb. exists ρ. split; [exact Hl | split; [rewrite Forall_snoc; exact Hh | ]]. goal_subst Hψ.
Qed.

Theorem call_true_agree : forall φ ψ,
  agree_at mods_ok prog_obligations client_obligations number translate vc_obligations vc_mods_ok source_ok
    (call_prog p_true φ ψ).
Proof.
  intros φ ψ. unfold agree_at. norm_obs.
  split; [ | reflexivity]. split.
  - intros (Hc & Hb). split.
    + transfer Hc. hyps_of Hh. destruct Hh as (H0 & _).
      exists (vset_int (vset_len ρ "old.a" (vlen ρ "a")) "old.x" (vint ρ "x")).
      split; [apply vset_int_nonneg, vset_len_nonneg; [exact Hl | apply Hl] | split].
      * repeat constructor; cbn; lia.
      * cbn. lia.
    + transfer Hb. exists ρ. split; [exact Hl | split; [exact Hh | ]]. goal_subst Hψ.
  - intros (Hc & Hb). split.
    + transfer Hc. hyps_of Hh. destruct Hh as (H0 & H1 & _).
      exists (vset_len ρ "tmp.0" (vlen ρ "a")).
      split; [apply vset_len_nonneg; [exact Hl | apply Hl] | split].
      * repeat constructor; cbn; lia.
      * cbn. lia.
    + transfer Hb. exists ρ. split; [exact Hl | split; [exact Hh | ]]. goal_subst Hψ.
Qed.
