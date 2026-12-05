(** * The language of lecture 9 inside that of lecture 10

    An expression of lecture 9 without lists is one of lecture 10: the
    atoms, conditions and values are the same types, the primitives
    [+], [−], [length] and [get] keep their names, and a call carries no
    ghost arguments.  [nil], [cons] and [match] have no image, and an
    expression or a program that uses them embeds to [None].

    The answer of lecture 9 is seen in lecture 10 with the state left as
    it was ([embed_answer]): an expression of lecture 9 neither reads nor
    writes.  On the examples of lecture 9 without lists the two
    evaluators agree, for every fuel up to a bound ([agree_upto], used in
    Tests.v).  In the first release this is a test, not a theorem (plan,
    stage 1). *)

From Stdlib Require Import String List Bool ZArith.
Import ListNotations.
Require Liquid.Lang.Syntax Liquid.Lang.Eval.
From Hoare.Lang Require Import Syntax Store Eval.

Module L := Liquid.Lang.Syntax.
Module LE := Liquid.Lang.Eval.

Definition embed_prim (p : L.prim) : option prim :=
  match p with
  | L.PAdd => Some PAdd
  | L.PSub => Some PSub
  | L.PLength => Some PLength
  | L.PGet => Some PGet
  | L.PNil | L.PCons => None
  end.

Fixpoint embed_expr (e : L.expr) : option expr :=
  match e with
  | L.ERet a => Some (ERet a)
  | L.EPrim x p args e' =>
      match embed_prim p, embed_expr e' with
      | Some q, Some e'' => Some (EPrim x q args e'')
      | _, _ => None
      end
  | L.ECall x f args e' =>
      match embed_expr e' with Some e'' => Some (ECall x f args [] e'') | None => None end
  | L.EIf c e1 e2 =>
      match embed_expr e1, embed_expr e2 with
      | Some e1', Some e2' => Some (EIf c e1' e2')
      | _, _ => None
      end
  | L.EMatch _ _ _ _ _ => None
  end.

Definition embed_fun (fd : L.fundef) : option fundef :=
  match embed_expr (L.fd_body fd) with
  | Some b => Some (mkFun (L.fd_name fd) (L.fd_params fd) (L.fd_ret fd) b)
  | None => None
  end.

Fixpoint embed_prog (P : L.prog) : option prog :=
  match P with
  | [] => Some []
  | fd :: P' =>
      match embed_fun fd, embed_prog P' with
      | Some fd', Some P'' => Some (fd' :: P'')
      | _, _ => None
      end
  end.

Definition embed_stuck (why : LE.stuck) : stuck :=
  match why with
  | LE.SBounds l i n => SBounds l i n
  | LE.SType what => SType what
  end.

(** The answer of lecture 9 in the state [σ], which it does not change. *)
Definition embed_answer (σ : store) (a : LE.answer) : answer :=
  match a with
  | LE.Value v => Value v σ
  | LE.Timeout => Timeout
  | LE.Stuck why => Stuck (embed_stuck why)
  end.

(** ** Comparing the answers *)

Definition value_eq_dec (v w : value) : {v = w} + {v <> w}.
Proof.
  decide equality; first [apply Z.eq_dec | apply bool_dec | apply (list_eq_dec Z.eq_dec)].
Defined.

Definition stuck_eq_dec (a b : stuck) : {a = b} + {a <> b}.
Proof.
  decide equality; first [apply Z.eq_dec | apply string_dec | apply (list_eq_dec Z.eq_dec)].
Defined.

Definition binding_eq_dec (p q : string * value) : {p = q} + {p <> q}.
Proof. decide equality; first [apply value_eq_dec | apply string_dec]. Defined.

Definition store_eq_dec : forall (σ σ' : store), {σ = σ'} + {σ <> σ'} := list_eq_dec binding_eq_dec.

Definition answer_eq_dec (a b : answer) : {a = b} + {a <> b}.
Proof.
  decide equality; first [apply value_eq_dec | apply store_eq_dec | apply stuck_eq_dec].
Defined.

(** The run of lecture 10 on the embedding, [None] if there is none. *)
Definition run_embedded (k : nat) (P : L.prog) (σ : store) (ρ : env) (e : L.expr) : option answer :=
  match embed_prog P, embed_expr e with
  | Some P', Some e' => Some (evalFuel k P' σ ρ e')
  | _, _ => None
  end.

(** It agrees with the run of lecture 9 seen in [σ]. *)
Definition agrees (k : nat) (P : L.prog) (σ : store) (ρ : env) (e : L.expr) : bool :=
  match run_embedded k P σ ρ e with
  | Some a => if answer_eq_dec a (embed_answer σ (LE.evalFuel k P ρ e)) then true else false
  | None => false
  end.

(** For every fuel below [n]. *)
Definition agree_upto (n : nat) (P : L.prog) (σ : store) (ρ : env) (e : L.expr) : bool :=
  forallb (fun k => agrees k P σ ρ e) (seq 0 n).
