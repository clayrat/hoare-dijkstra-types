(** * Algorithm 1: the backward [wp]

    [wp c k] goes back over the command and substitutes into its
    continuation [k : wpf], as on the slide:

      skip:        k
      x := t:      wpTerm(t, λu. k[u/x])
      a := b:      k[b/a]                          (arrays: only a variable)
      a[i] := t:   wpTerm(i, λu. wpTerm(t, λ_. (0 ≤ u ∧ u < len a) ∧ k))
      pop a:       (0 < len a) ∧ k[len a − 1 / len a]
      c₁; c₂:      wp(c₁, wp(c₂, k))
      if b …:      (b ⇒ wp(c₁, k)) ∧ (¬b ⇒ wp(c₂, k))
      while b inv I do c, with result r = cl.N and stable context R:
                   (I ∧ R) ∧ ∀r ∀r.y₁ … ∀r.yₙ. (I ∧ ¬b)[r.y/y] ⇒ k[r.y/y]
      call p:      P ∧ ∀r ∀r.y₁ … ∀r.yₙ. Q[r.y/y, y/old.y] ⇒ k[r.y/y]

    For a loop y₁ … yₙ is [mod(c)] of its body; for a call, the
    [modifies] X of the contract (P, Q, X) of [p].  The result [r = cl.N]
    comes from the numbering pass.  In Q a variable [y] is its value
    after the call: the copy [r.y] for [y] in X, [y] itself outside X
    (the rule of [modifies]); [old.y] is its value before the call, [y].
    The copies are named as algorithm 2 will name them on the
    translation.  [a[i] := t] keeps the length of [a], and [k] does not
    see the content.  For [pop] the node [len a] is replaced by a term
    with [wsubst_node]: [len a] is no variable that [fsubst] could
    replace.  Conditions have no reads; [check_program]
    checks it.

    The body of a loop is a triple of its own, {I ∧ R ∧ b} c {I}, from
    the empty context ([loop_obligations], with the scope [loop.j]): no
    fact about the values before the loop gets under it, as in the check
    of the procedure [loop.j] by algorithm 2.  Inside a procedure I and R
    may mention [old.x], a free name of its triple.  R comes from the
    pass Known, by the name of the loop; [with_R] says whether the goal
    on entry is I ∧ R, as in the checks, or I alone, as in the premise of
    the conditional lemma of Known.

    Substitution into [wpf] ([wsubst] and [wsubst_node] of Logic/Wpf.v,
    with [walls] for the binders of the copies) goes into goals and
    hypotheses and through the binders without renaming.  It captures nothing: the bound names
    are [rd.N] and the copies [cl.N.y], numbered once in the program,
    and a substituted term holds the variables of the program, [old.x]
    and names bound further up the path, none of which is bound again
    below (plan, stage 5). *)

From Stdlib Require Import String List Bool ZArith.
Import ListNotations.
From Liquid.Logic Require Import Formula Subst Obligation.
From Liquid.Refine Require Import Spec(extend).
From Liquid.Refine Require Import Wp(wpf(..), flatten).
From Liquid.Solver Require Import Diff(node(..)).
From Hoare.Logic Require Import Wpf.
From Hoare.Lang Require Import Names Syntax.
From Hoare.While Require Import Syntax Mod Known.
From Hoare.Vc Require Import Term.

Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** The substitutions of a call *)

(** [x ↦ y] in the namespace of the type [T]. *)
Definition rename (T : ty) (x y : string) (s : subst) : subst :=
  match T with TyArr => add_arr x y s | _ => add_int x (TVar y) s end.

(** The postcondition of a callee at the call with result [r]:
    [old.y ↦ y] for every state variable, [y ↦ r.y] for [y] in X. *)
Fixpoint call_subst (Δ : senv) (r : string) (X : list string) : subst :=
  match Δ with
  | [] => subst_empty
  | (y, T) :: Δ' =>
      let s := rename T (old_name y) y (call_subst Δ' r X) in
      if memb y X then rename T y (copy_name r y) s else s
  end.

(** The continuation after the call: [y ↦ r.y] for [y] in X. *)
Fixpoint copy_subst (Δ : senv) (r : string) (X : list string) : subst :=
  match Δ with
  | [] => subst_empty
  | (y, T) :: Δ' =>
      if memb y X then rename T y (copy_name r y) (copy_subst Δ' r X) else copy_subst Δ' r X
  end.

(** ** wp *)

Section Wp.
  Variable procs : list wproc.
  Variable Δ : senv.
  Variable Rs : rtable.
  Variable with_R : bool.
  Variable scope : string.

  Definition unsupported (what : string) : wpf := WGoal (LPre scope what "") ffalse.

  (** The goal on entry to the loop [lp]. *)
  Definition entry_goal (inv : formula) (lp : string) : formula :=
    fconj (inv :: if with_R then known_R Rs lp else []).

  Fixpoint wp (c : cmd) (k : wpf) : wpf :=
    match c with
    | CSkip => k
    | CAssign x t =>
        match state_type Δ x with
        | TyArr =>
            match t with
            | WVar b => wsubst (add_arr x b subst_empty) k
            | _ => unsupported "array assignment"
            end
        | _ => wpTerm scope t (fun u => wsubst (add_int x u subst_empty) k)
        end
    | CSet a i t =>
        wpTerm scope i (fun u => wpTerm scope t (fun _ =>
          WAnd (WGoal (LPre scope (prim_name PSet) a) (bounds u a)) k))
    | CPop a =>
        WAnd (WGoal (LPre scope (prim_name PPop) a) (FLt (TConst 0) (TLen a)))
             (wsubst_node (NLen a) (TSub (TLen a) (TConst 1)) k)
    | CSeq c1 c2 => wp c1 (wp c2 k)
    | CIf b c1 c2 =>
        let p := wcond_formula b in
        WAnd (WImp p (wp c1 k)) (WImp (FNot p) (wp c2 k))
    | CWhile r lp b inv body =>
        let X := wmods procs body in
        let s := copy_subst Δ r X in
        WAnd (WGoal (LPre scope lp r) (entry_goal inv lp))
             (WAll r (walls (map (copy_name r) X)
                (WImp (fsubst s (fand inv (FNot (wcond_formula b)))) (wsubst s k))))
    | CCall r p =>
        match find_proc p procs with
        | Some pr =>
            let X := pr_mod pr in
            WAnd (WGoal (LPre scope p r) (fconj (pr_pre pr)))
                 (WAll r (walls (map (copy_name r) X)
                    (WImp (fsubst (call_subst Δ r X) (pr_post pr)) (wsubst (copy_subst Δ r X) k))))
        | None => WGoal (LPre scope p r) ffalse
        end
    end.
End Wp.

(** ** The bodies of loops *)

(** The hypotheses of the body of a loop: I, R, b. *)
Definition body_hyps (Rs : rtable) (lp : string) (inv : formula) (b : wcond) : list formula :=
  fold_left extend (inv :: known_R Rs lp ++ [wcond_formula b]) [].

Section Loops.
  Variable procs : list wproc.
  Variable Δ : senv.
  Variable Rs : rtable.
  Variable with_R : bool.

  Fixpoint loop_obligations (c : cmd) : list obligation :=
    match c with
    | CWhile _ lp b inv body =>
        flatten (body_hyps Rs lp inv b) (wp procs Δ Rs with_R lp body (WGoal (LResult lp) inv))
          ++ loop_obligations body
    | CSeq c1 c2 | CIf _ c1 c2 => loop_obligations c1 ++ loop_obligations c2
    | CSkip | CAssign _ _ | CSet _ _ _ | CPop _ | CCall _ _ => []
    end.
End Loops.
