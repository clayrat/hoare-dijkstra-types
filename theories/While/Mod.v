(** * The variables a command may change

    [wmod procs c] is read off the syntax: an assignment changes its
    variable, [a[i] := t] and [pop a] change [a], a loop changes what its
    body changes, and [call p] changes the [modifies] of [p] in the table
    of procedures.  An unknown procedure changes nothing; the check of
    the translation rejects the call.  The list may repeat a name;
    [wmods] is the same without repetitions: the copies of a loop. *)

From Stdlib Require Import String List Bool.
Import ListNotations.
From Hoare.While Require Import Syntax.

Local Open Scope list_scope.

Fixpoint find_proc (p : string) (procs : list wproc) : option wproc :=
  match procs with
  | [] => None
  | pr :: procs' => if String.eqb (pr_name pr) p then Some pr else find_proc p procs'
  end.

Definition proc_mod (procs : list wproc) (p : string) : list string :=
  match find_proc p procs with Some pr => pr_mod pr | None => [] end.

Fixpoint wmod (procs : list wproc) (c : cmd) : list string :=
  match c with
  | CSkip => []
  | CAssign x _ => [x]
  | CSet a _ _ | CPop a => [a]
  | CSeq c1 c2 | CIf _ c1 c2 => wmod procs c1 ++ wmod procs c2
  | CWhile _ _ _ _ c' => wmod procs c'
  | CCall _ p => proc_mod procs p
  end.

Definition wmods (procs : list wproc) (c : cmd) : list string := nodup string_dec (wmod procs c).
