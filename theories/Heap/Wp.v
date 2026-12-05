(** * Algorithm 1 on the heap: the rule of [pop]

    [hwp] is [wp] of Vc/Wp.v on the commands of the heap variant: the
    same rules for [skip], [x := t] (an integer: an address name is never
    assigned), [a[i] := t], [;] and [if], with [wpTerm] for the reads.
    The rule of [pop b] changes (plan, stage 9).  [pop b] shortens the
    array at the address of [b], and every address name at that address
    sees it.  Let A be the address names under [len] in the continuation
    k, other than b, in the order of their first occurrence.  The result
    is the goal [0 < len b] and a branch for every way to put each a of
    A into one of the cases [a < b], [a = b], [b < a]:

      0 < len b  ∧  ⋀ over the 3ᵏ choices of the cases:
                      the cases ⇒ k[len b − 1 / len b][len b − 1 / len a, for a = b]

    with the hypothesis [len a = len b] for every a in the case [a = b]:
    one address, one array.  The cases compare addresses, as integers.
    [len b] is replaced first, so the term put for [len a] is not
    shortened twice.  With k names there are 3ᵏ branches; in
    demonstration 2, k = 1.

    Three cases, not [a = b] and [a ≠ b]: a hypothesis [a ≠ b] is a
    disjunction, which the difference solver drops; [a < b] and [b < a]
    are edges of its graph.  The equality [len a = len c] of two names at
    one address is added in these branches only: no general congruence
    is generated.

    A loop or a call gets the goal [false]: the checker rejects them. *)

From Stdlib Require Import String List Bool ZArith.
Import ListNotations.
From Liquid.Logic Require Import Formula Subst Obligation.
From Liquid.Refine Require Import Wp(wpf(..)).
From Liquid.Solver Require Import Diff(node(..)).
From Hoare.Logic Require Import Wpf(wsubst, wsubst_node).
From Hoare.Lang Require Import Syntax.
From Hoare.While Require Import Syntax Mod.
From Hoare.Vc Require Import Term.

Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** The names under [len] *)

Fixpoint wlens (w : wpf) : list string :=
  match w with
  | WGoal _ g => flens g
  | WAnd w1 w2 => wlens w1 ++ wlens w2
  | WImp h w' => flens h ++ wlens w'
  | WAll _ w' => wlens w'
  end.

(** The names of [l] not in [seen], once each, in their order. *)
Fixpoint fresh_names (seen l : list string) : list string :=
  match l with
  | [] => []
  | x :: l' => if memb x seen then fresh_names seen l' else x :: fresh_names (x :: seen) l'
  end.

(** The names that may share the address of [b]. *)
Definition aliases (b : string) (k : wpf) : list string := fresh_names [b] (wlens k).

(** ** The rule of [pop] *)

Definition shortened (b : string) : term := TSub (TLen b) (TConst 1).

Fixpoint pop_branches (b : string) (A : list string) (k : wpf) : wpf :=
  match A with
  | [] => k
  | a :: A' =>
      WAnd (WImp (FLt (TVar a) (TVar b)) (pop_branches b A' k))
        (WAnd (WImp (FEq (TVar a) (TVar b)) (WImp (FEq (TLen a) (TLen b))
                 (pop_branches b A' (wsubst_node (NLen a) (shortened b) k))))
              (WImp (FLt (TVar b) (TVar a)) (pop_branches b A' k)))
  end.

Definition pop_rule (scope b : string) (k : wpf) : wpf :=
  WAnd (WGoal (LPre scope (prim_name PPop) b) (FLt (TConst 0) (TLen b)))
       (pop_branches b (aliases b k) (wsubst_node (NLen b) (shortened b) k)).

(** ** wp *)

Section Wp.
  Variable scope : string.

  Fixpoint hwp (c : cmd) (k : wpf) : wpf :=
    match c with
    | CSkip => k
    | CAssign x t => wpTerm scope t (fun u => wsubst (add_int x u subst_empty) k)
    | CSet a i t =>
        wpTerm scope i (fun u => wpTerm scope t (fun _ =>
          WAnd (WGoal (LPre scope (prim_name PSet) a) (bounds u a)) k))
    | CPop b => pop_rule scope b k
    | CSeq c1 c2 => hwp c1 (hwp c2 k)
    | CIf b c1 c2 =>
        let p := wcond_formula b in
        WAnd (WImp p (hwp c1 k)) (WImp (FNot p) (hwp c2 k))
    | CWhile r lp _ _ _ => WGoal (LPre scope lp r) ffalse
    | CCall r p => WGoal (LPre scope p r) ffalse
    end.
End Wp.
