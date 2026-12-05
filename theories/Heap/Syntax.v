(** * The heap variant: triples over a heap

    The extension of stage 9 (decision 8).  Arrays live in a heap, a
    finite map from addresses to arrays; an address is an integer.  A
    triple declares its integer variables and, apart from them, its
    address names.  An address name holds the address of an array, is
    immutable and is the only way to an array: [a[t] := t], [pop a] and
    the reads [a[t]], [len a] take an address name.  No address is
    assigned or computed, nothing is allocated or freed, so the array at
    the address of every name stays there.  Two names may share an
    address: that is the aliasing of the lecture.

    Commands are those of While/Syntax.v without calls and loops, which
    the checker rejects (Heap/Typing.v): the first release has no rule
    for a call or a loop that writes to the heap (plan, stage 9).  An
    address name may be read as an integer, as in [if a = b then …]; it
    is no array variable, and [a := t] is rejected.

    In formulas an address name is both an integer, its address, for
    [a = b] and [a < b], and a name under [len], the length of its
    array.  The logic does not change: the two are independent values of
    a valuation, linked only by the rule of [pop] (Heap/Wp.v).

    [hnumber] is the numbering pass of While/Number.v on the command: it
    names the reads [rd.N].  The main line does not see the heap: no
    definition of stages 1–8 changes for it. *)

From Stdlib Require Import String List.
Import ListNotations.
From Liquid.Logic Require Import Formula.
From Hoare.While Require Import Syntax Number.

Record htriple : Type := mkHTriple {
  h_vars : list string;       (** the integer variables *)
  h_addrs : list string;      (** the address names *)
  h_pre : list formula;
  h_cmd : cmd;
  h_post : formula
}.

Definition hnumber (H : htriple) : htriple :=
  let '(c, _) := num_cmd (h_cmd H) (mkCnt 0 0 0) in
  mkHTriple (h_vars H) (h_addrs H) (h_pre H) c (h_post H).
