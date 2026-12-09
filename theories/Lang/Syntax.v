(** * The language of algorithm 2: the ANF of lecture 9 with state

    Types, atoms and conditions are those of lecture 9, imported from the
    submodule unchanged.  The primitives and the expressions are new,
    since a closed inductive type cannot be extended (plan, «Переиспользование»):

    - the pure primitives [set(a, i, v)] and [pop(a)] return a new array;
      only [write] stores it in a state variable;
    - [read y] and [write y a] read and write a state variable [y] of the
      typing context Δ ([senv]);
    - a call carries ghost arguments besides its arguments ([garg]):
      [old.y] of the caller or its own ghost parameters [gh.y], by
      constructor, not by the form of a name.  Only the generator reads
      them; the evaluator skips them, and in user mode the list is empty
      (plan, stage 1).

    Lists and [match] of lecture 9 are left out (plan, «Результат и
    границы»). *)

From Stdlib Require Import String List ZArith.
Import ListNotations.
From Liquid.Common Require Import Assoc.
From Liquid.Lang Require Export Syntax(ty(..), ty_eq_dec, ty_eqb, atom(..), cmp(..), cond(..)).

Local Open Scope string_scope.

Inductive prim : Type := PAdd | PSub | PLength | PGet | PSet | PPop.

(** A ghost argument: [GOld y] is [old.y], the value of the state
    variable [y] on entry to the calling procedure; [GGh y] is [gh.y], a
    ghost parameter of the calling procedure of a loop. *)
Inductive garg : Type :=
| GOld (y : string)
| GGh (y : string).

Inductive expr : Type :=
| ERet (a : atom)
| EPrim (x : string) (p : prim) (args : list atom) (e : expr)
| ECall (x : string) (f : string) (args : list atom) (ghosts : list garg) (e : expr)
| ERead (x : string) (y : string) (e : expr)
| EWrite (y : string) (a : atom) (e : expr)
| EIf (c : cond) (e1 e2 : expr).

Record fundef : Type := mkFun {
  fd_name : string;
  fd_params : list (string * ty);
  fd_ret : ty;
  fd_body : expr
}.

Definition prog : Type := list fundef.

(** The typing context Δ of the state variables. *)
Definition senv : Type := list (string * ty).

(** The type of the state variable [y] in Δ; [unit] when [y] is not in
    Δ, which the checkers rule out. *)
Definition state_type (Δ : senv) (y : string) : ty :=
  match assoc y Δ with Some T => T | None => TyUnit end.

Fixpoint find_fun (f : string) (P : prog) : option fundef :=
  match P with
  | [] => None
  | d :: P' => if String.eqb f (fd_name d) then Some d else find_fun f P'
  end.

Definition prim_name (p : prim) : string :=
  match p with
  | PAdd => "+" | PSub => "-" | PLength => "length" | PGet => "get" | PSet => "set" | PPop => "pop"
  end.

(** ** Helpers for writing programs, as in lecture 9 *)

Coercion AVar : string >-> atom.

Definition num (z : Z) : atom := ANum z.
Definition ladd (x : string) (a b : atom) (e : expr) : expr := EPrim x PAdd [a; b] e.
Definition lsub (x : string) (a b : atom) (e : expr) : expr := EPrim x PSub [a; b] e.
Definition llength (x : string) (a : atom) (e : expr) : expr := EPrim x PLength [a] e.
Definition lget (x : string) (a i : atom) (e : expr) : expr := EPrim x PGet [a; i] e.
Definition lset (x : string) (a i v : atom) (e : expr) : expr := EPrim x PSet [a; i; v] e.
Definition lpop (x : string) (a : atom) (e : expr) : expr := EPrim x PPop [a] e.
Definition lcall (x : string) (f : string) (args : list atom) (e : expr) : expr := ECall x f args [] e.
Definition lread (x y : string) (e : expr) : expr := ERead x y e.
Definition lwrite (y : string) (a : atom) (e : expr) : expr := EWrite y a e.
Definition ifc (c : cmp) (a1 a2 : atom) (e1 e2 : expr) : expr := EIf (CCmp c a1 a2) e1 e2.
