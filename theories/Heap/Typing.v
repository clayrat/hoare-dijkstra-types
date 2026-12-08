(** * The checker of the heap variant

    Commands with a heap have no translation, so no check of types
    through it: the variant has a small checker of its own (plan,
    stage 9).  Without it the guarantee fails, as with [x := z] of
    stage 5: a command over an undeclared name has few obligations and
    a stuck run.

    - The names: the integer variables and the address names are
      distinct plain names, not reserved.
    - The terms: a variable is declared, an integer or an address name;
      [len a] and [a[t]] take an address name.
    - The commands: [x := t] assigns an integer variable, never an
      address name; [a[i] := t] and [pop a] take an address name;
      conditions have no reads; [while] and [call] are rejected.
    - The pre- and postcondition: no unknowns and no booleans; their
      integers are declared names of either kind, the names under [len]
      are address names.  The scope is assembled by hand, without
      [scope_of] of lecture 9, whose integers and arrays are apart.

    [bind_tt] splits a sequence of checks that passed; [addr_ok_in]
    and [addr_name]: a name accepted as an address name is one, and is
    declared. *)

From Stdlib Require Import String List Bool.
Import ListNotations.
From Liquid.Common Require Import Result.
From Liquid.Logic Require Import Formula.
From Liquid.Lang Require Import Typing(distinct).
From Hoare.Lang Require Import Names.
From Hoare.While Require Import Syntax Mod.
From Hoare.Heap Require Import Syntax.

Local Open Scope string_scope.

Section Check.
  Variable H : htriple.

  Definition hnames : list string := h_vars H ++ h_addrs H.

  Definition is_var (x : string) : bool := memb x (h_vars H).
  Definition is_addr (a : string) : bool := memb a (h_addrs H).

  Definition addr_ok (a : string) : result string unit := require (is_addr a) ("not an address name: " ++ a).

  Fixpoint hterm_ok (t : wterm) : result string unit :=
    match t with
    | WVar x => require (memb x hnames) ("not a variable: " ++ x)
    | WNum _ => Ok tt
    | WAdd t1 t2 | WSub t1 t2 => let* _ := hterm_ok t1 in hterm_ok t2
    | WLen a => addr_ok a
    | WGet _ a i => let* _ := addr_ok a in hterm_ok i
    end.

  Definition hcond_ok (b : wcond) : result string unit :=
    let* _ := require (cond_pure b) "a read in a condition" in
    match b with WLt t1 t2 | WLe t1 t2 | WEq t1 t2 => let* _ := hterm_ok t1 in hterm_ok t2 end.

  Fixpoint hcmd_ok (c : cmd) : result string unit :=
    match c with
    | CSkip => Ok tt
    | CAssign x t =>
        let* _ := require (negb (is_addr x)) ("an address name is immutable: " ++ x) in
        let* _ := require (is_var x) ("not a variable: " ++ x) in
        hterm_ok t
    | CSet a i t => let* _ := addr_ok a in let* _ := hterm_ok i in hterm_ok t
    | CPop a => addr_ok a
    | CSeq c1 c2 => let* _ := hcmd_ok c1 in hcmd_ok c2
    | CIf b c1 c2 => let* _ := hcond_ok b in let* _ := hcmd_ok c1 in hcmd_ok c2
    | CWhile _ _ _ _ _ => Err "a loop in the heap variant"
    | CCall _ p => Err ("a call in the heap variant: " ++ p)
    end.

  Definition hformula_ok (p : formula) : bool :=
    kfree p && forallb (fun x => memb x hnames) (fvars p) && forallb is_addr (flens p)
    && match fbvars p with [] => true | _ => false end.

  Definition ty_heap : result string unit :=
    let* _ := require (distinct hnames && forallb var_ok hnames) "variables and address names" in
    let* _ := require (forallb hformula_ok (h_post H :: h_pre H)) "the pre- and postcondition: scope or sorts" in
    hcmd_ok (h_cmd H).
End Check.

(** ** What a check gives *)

Lemma bind_tt : forall (r k : result string unit), bind r (fun _ => k) = Ok tt -> r = Ok tt /\ k = Ok tt.
Proof. intros [[] | e] k E; cbn in E; [split; [reflexivity | exact E] | discriminate E]. Qed.

Lemma addr_ok_in : forall {H : htriple} a, addr_ok H a = Ok tt -> In a (h_addrs H).
Proof. intros H a E. unfold addr_ok, is_addr in E. apply require_ok in E. now apply memb_In. Qed.

Lemma addr_name : forall {H : htriple} a, In a (h_addrs H) -> In a (hnames H).
Proof. intros H a Ha. unfold hnames. apply in_or_app. now right. Qed.
