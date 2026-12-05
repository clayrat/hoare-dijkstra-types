(** * The language of algorithm 1: WHILE commands

    Terms read the state: variables, constants, sums, differences, the
    length [len a] and the element [a[t]].  Conditions compare two terms;
    the checker requires them to have no reads (plan, stage 5).  Every
    variable of a command is a state variable of Δ.

    A loop carries its invariant, a formula of lecture 9 over the state;
    inside a procedure it may mention [old.x], the value of [x] on entry
    to the procedure.  A procedure is a named command without parameters
    with a contract (P, Q, X); a program is a table of procedures, which
    may call each other and themselves, and a main triple, whose pre- and
    postcondition do not mention [old] (decision 11).

    Some nodes carry name slots, filled by the numbering pass
    [While/Number.v] before [wp] and the translation (decision 10): the
    result [rd.N] of a read [a[t]], the result [cl.N] of a call or a loop,
    and the procedure [loop.j] of a loop.  Programs are written with
    empty slots. *)

From Stdlib Require Import String List Bool ZArith.
Import ListNotations.
From Liquid.Logic Require Import Formula.
From Hoare.Lang Require Import Syntax.

Inductive wterm : Type :=
| WVar (x : string)
| WNum (z : Z)
| WAdd (t1 t2 : wterm)
| WSub (t1 t2 : wterm)
| WLen (a : string)
| WGet (r : string) (a : string) (i : wterm).

Inductive wcond : Type :=
| WLt (t1 t2 : wterm)
| WLe (t1 t2 : wterm)
| WEq (t1 t2 : wterm).

Inductive cmd : Type :=
| CSkip
| CAssign (x : string) (t : wterm)
| CSet (a : string) (i t : wterm)
| CPop (a : string)
| CSeq (c1 c2 : cmd)
| CIf (b : wcond) (c1 c2 : cmd)
| CWhile (r lp : string) (b : wcond) (inv : formula) (c : cmd)
| CCall (r : string) (p : string).

Record wproc : Type := mkProc {
  pr_name : string;
  pr_pre : list formula;
  pr_post : formula;
  pr_mod : list string;
  pr_body : cmd
}.

Record wprog : Type := mkWProg {
  w_delta : senv;
  w_procs : list wproc;
  w_pre : list formula;
  w_main : cmd;
  w_post : formula
}.

(** ** Pure terms and conditions in the logic

    A term without reads is a term of the logic as it stands; conditions
    of [if] and [while] have no reads ([cond_pure], checked by
    [check_program]), so a condition is a formula.  [pterm] sends a read
    to its name, a value that is never used on a checked program. *)

Fixpoint pure (t : wterm) : bool :=
  match t with
  | WGet _ _ _ => false
  | WAdd t1 t2 | WSub t1 t2 => pure t1 && pure t2
  | WVar _ | WNum _ | WLen _ => true
  end.

Fixpoint pterm (t : wterm) : term :=
  match t with
  | WVar x => TVar x
  | WNum z => TConst z
  | WAdd t1 t2 => TAdd (pterm t1) (pterm t2)
  | WSub t1 t2 => TSub (pterm t1) (pterm t2)
  | WLen a => TLen a
  | WGet r _ _ => TVar r
  end.

(** The invariants written in [c], nested loops included. *)
Fixpoint invs (c : cmd) : list formula :=
  match c with
  | CWhile _ _ _ inv body => inv :: invs body
  | CSeq c1 c2 | CIf _ c1 c2 => invs c1 ++ invs c2
  | CSkip | CAssign _ _ | CSet _ _ _ | CPop _ | CCall _ _ => []
  end.

Definition cond_pure (b : wcond) : bool :=
  match b with WLt t1 t2 | WLe t1 t2 | WEq t1 t2 => pure t1 && pure t2 end.

Definition wcond_formula (b : wcond) : formula :=
  match b with
  | WLt t1 t2 => FLt (pterm t1) (pterm t2)
  | WLe t1 t2 => FLe (pterm t1) (pterm t2)
  | WEq t1 t2 => FEq (pterm t1) (pterm t2)
  end.
