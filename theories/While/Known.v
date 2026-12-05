(** * The pass Known: the stable context R of a loop

    A syntactic pass forward from the precondition of a triple, the rule
    of constancy applied to every fact (plan, stage 5):

    - a command [c′] drops the facts whose variables are in [mod(c′)];
      [old.x] is in no [mod], so a fact [y = old.y] stays while [y] is
      not changed;
    - [x := t] without reads and without [x] in [t] adds [x = t], for an
      integer [x];
    - after [if b then c₁ else c₂]: the facts known after both branches,
      the first under [b], the second under [¬b];
    - at a loop, R is the known facts without the variables of
      [mod(c)]; inside its body R, I and b are known, after it R, I and
      [¬b].

    The result is the facts after the command and the table of R by the
    name [loop.j] of every loop, nested loops included; the numbering
    pass makes the names unique.  Known only proposes R: both algorithms
    check it, as part of the goal I ∧ R on entry to the loop.  The
    conditional lemma of Contracts.v says that it causes no rejection
    that the loop obligations of I would not cause. *)

From Stdlib Require Import String List Bool.
Import ListNotations.
From Liquid.Common Require Import Assoc.
From Liquid.Logic Require Import Formula.
From Liquid.Refine Require Import Spec(extend).
From Liquid.Refine Require Import Env(fnames).
From Hoare.Lang Require Import Names Syntax.
From Hoare.While Require Import Syntax Mod.

Local Open Scope list_scope.

(** The facts that mention no variable of X. *)
Definition kill (X : list string) (K : list formula) : list formula :=
  filter (fun p => negb (existsb (fun y => memb y X) (fnames p))) K.

Definition inter (K1 K2 : list formula) : list formula :=
  filter (fun p => existsb (formula_eqb p) K2) K1.

(** The table of the stable contexts by the names of the loops. *)
Definition rtable : Type := list (string * list formula).

Definition known_R (Rs : rtable) (lp : string) : list formula :=
  match assoc lp Rs with Some R => R | None => [] end.

Section Known.
  Variable procs : list wproc.
  Variable Δ : senv.

  Definition assign_fact (x : string) (t : wterm) (K : list formula) : list formula :=
    match state_type Δ x with
    | TyInt => if pure t && negb (memb x (tvars (pterm t))) then extend K (FEq (TVar x) (pterm t)) else K
    | _ => K
    end.

  Fixpoint known (K : list formula) (c : cmd) : list formula * rtable :=
    match c with
    | CSkip => (K, [])
    | CAssign x t => (assign_fact x t (kill [x] K), [])
    | CSet a _ _ | CPop a => (kill [a] K, [])
    | CSeq c1 c2 =>
        let '(K1, T1) := known K c1 in
        let '(K2, T2) := known K1 c2 in
        (K2, T1 ++ T2)
    | CIf b c1 c2 =>
        let '(K1, T1) := known (extend K (wcond_formula b)) c1 in
        let '(K2, T2) := known (extend K (FNot (wcond_formula b))) c2 in
        (inter K1 K2, T1 ++ T2)
    | CWhile _ lp b inv body =>
        let R := kill (wmod procs body) K in
        let '(_, T) := known (extend (extend R inv) (wcond_formula b)) body in
        (extend (extend R inv) (FNot (wcond_formula b)), (lp, R) :: T)
    | CCall _ p => (kill (proc_mod procs p) K, [])
    end.
End Known.

(** ** Where the pass starts

    The main triple from its precondition φ; a procedure from
    P ∧ x̄ = old.x̄, the precondition of its triple in [check_procs].
    The translation takes R from the same tables. *)

(** [y = old.y], or [len y = len old.y] for an array. *)
Definition entry_eq (y : string) (T : ty) : formula :=
  match T with
  | TyArr => FEq (TLen y) (TLen (old_name y))
  | _ => FEq (TVar y) (TVar (old_name y))
  end.

Definition entry_hyps (Δ : senv) : list formula := map (fun p => entry_eq (fst p) (snd p)) Δ.

(** The precondition of the triple of a procedure. *)
Definition proc_pre (W : wprog) (pr : wproc) : list formula := pr_pre pr ++ entry_hyps (w_delta W).

(** The stable contexts of the loops of the main command and of a body. *)
Definition main_Rs (W : wprog) : rtable := snd (known (w_procs W) (w_delta W) (w_pre W) (w_main W)).

Definition proc_Rs (W : wprog) (pr : wproc) : rtable :=
  snd (known (w_procs W) (w_delta W) (proc_pre W pr) (pr_body pr)).
