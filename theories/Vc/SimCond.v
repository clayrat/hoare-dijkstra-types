(** * What the simulation asks of a command

    The conditions that one proof establishes and the other uses: the
    simulation of Vc/Sim.v holds for a command that meets them, and
    Vc/Source.v derives them from [source_ok].  Both import this module;
    neither imports the other.

    - [vmode]: where the triple stands, in the main command, the body of
      a procedure or the body of a loop.  [ictx] is the scope of an
      invariant and of a stable context there: Δ, and outside the main
      command also the names [old.y] of Δ.
    - [wterm_ok]: a variable of a term is an integer of Δ, [len a] and
      [a[i]] take an array of Δ, a read is named [rd.N].  [wcond_ok]: a
      condition has no reads and compares two such terms.
    - [fun_fact f c]: the translation has a function [f] without
      parameters that returns [unit], and the contract of [f] in the
      table is [c].  [proc_fact]: that with the contract of the
      procedure, whose precondition is scoped over Δ and postcondition
      over ν, Δ and the names [old.y].
    - [loop_fact]: the function of a loop has [loop_contract] in the
      translation, and the invariant and the known stable context of the
      loop are scoped over [ictx].
    - [cmd_ok L]: the rules of a command, one for each constructor.  An
      integer variable is assigned a term as above, an array variable
      another array variable; [a[i] := t] and [pop a] take an array; the
      conditions of [if] and [while] are as above; the name bound by a
      call or a loop is a base of copies ([copy_base]); a call names a
      procedure of the table with [proc_fact].  At a loop the parameter
      [L] decides, given the loop and the rules of its body.
    - [wcmd_ok]: [cmd_ok] that asks [loop_fact] of a loop and does not
      enter its body. *)

From Stdlib Require Import String List.
Import ListNotations.
From Liquid.Common Require Import Assoc.
From Liquid.Lang Require Import Typing(nu).
From Liquid.Refine Require Import Env(scoped).
From Hoare.Lang Require Import Names Syntax.
From Hoare.HoareTy Require Import Spec.
From Hoare.While Require Import Syntax Mod Known Translate.

(** ** Modes: where the triple stands *)

Inductive vmode : Type := VMain | VProc | VLoop.

Definition inloop (m : vmode) : bool := match m with VLoop => true | _ => false end.

(** The scope of an invariant and of a stable context. *)
Definition ictx (m : vmode) (Δ : senv) : list (string * ty) :=
  match m with VMain => Δ | _ => Δ ++ old_ctx Δ end.

(** ** The conditions *)

Section Conditions.
  Variable Δ : senv.
  Variable m : vmode.
  Variable P : prog.
  Variable Sp : hspec.
  Variable procs : list wproc.
  Variable Rs : rtable.

  (** *** Terms and conditions *)

  Fixpoint wterm_ok (t : wterm) : Prop :=
    match t with
    | WVar x => assoc x Δ = Some TyInt
    | WNum _ => True
    | WAdd t1 t2 | WSub t1 t2 => wterm_ok t1 /\ wterm_ok t2
    | WLen a => assoc a Δ = Some TyArr
    | WGet r a i => (exists N, r = rd_name N) /\ assoc a Δ = Some TyArr /\ wterm_ok i
    end.

  Definition wcond_ok (b : wcond) : Prop :=
    cond_pure b = true /\
    match b with WLt t1 t2 | WLe t1 t2 | WEq t1 t2 => wterm_ok t1 /\ wterm_ok t2 end.

  (** *** Calls of procedures *)

  (** A function of the translation without parameters and its contract. *)
  Definition fun_fact (f : string) (c : hcontract) : Prop :=
    (exists fd, find_fun f P = Some fd /\ fd_params fd = [] /\ fd_ret fd = TyUnit) /\ hcontract_of Sp f = c.

  Definition proc_fact (p : string) (pr : wproc) : Prop :=
    fun_fact p (mkHC [] (pr_pre pr) (pr_post pr) (pr_mod pr)) /\
    Forall (scoped Δ) (pr_pre pr) /\ scoped ((nu, TyUnit) :: Δ ++ old_ctx Δ) (pr_post pr).

  (** *** Loops *)

  (** The procedure of a loop, its contract, the scope of I and R. *)
  Definition loop_fact (c : cmd) : Prop :=
    match c with
    | CWhile r lp b inv body =>
        fun_fact lp (loop_contract procs Δ Rs r lp b inv body) /\ Forall (scoped (ictx m Δ)) (inv :: known_R Rs lp)
    | _ => True
    end.

  (** *** Commands *)

  (** The rules of a command, one for each constructor: the types of
      its variables, the forms of the names it binds, the procedure of a
      call in the translation.  They are written once; the two readings
      of a command differ at a loop only, and there [L] decides: it
      takes the loop and what the rules say of its body. *)
  Fixpoint cmd_ok (L : cmd -> Prop -> Prop) (c : cmd) : Prop :=
    match c with
    | CSkip => True
    | CAssign x t =>
        (assoc x Δ = Some TyInt /\ wterm_ok t) \/
        (assoc x Δ = Some TyArr /\ exists b, t = WVar b /\ assoc b Δ = Some TyArr)
    | CSet a i t => assoc a Δ = Some TyArr /\ wterm_ok i /\ wterm_ok t
    | CPop a => assoc a Δ = Some TyArr
    | CSeq c1 c2 => cmd_ok L c1 /\ cmd_ok L c2
    | CIf b c1 c2 => wcond_ok b /\ cmd_ok L c1 /\ cmd_ok L c2
    | CWhile r _ b _ body => copy_base r = true /\ wcond_ok b /\ L c (cmd_ok L body)
    | CCall r p => copy_base r = true /\ exists pr, find_proc p procs = Some pr /\ proc_fact p pr
    end.

  (** What the simulation needs of a command: its loops are not entered,
      a loop has its procedure and its contract in the translation
      ([loop_fact]).  The body of a loop is another triple.  The other
      reading, [cgood] of Vc/Source.v, enters the bodies and asks
      nothing of the procedures of the loops. *)
  Definition wcmd_ok (c : cmd) : Prop := cmd_ok (fun c' _ => loop_fact c') c.
End Conditions.
