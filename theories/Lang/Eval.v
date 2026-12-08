(** * The evaluator with fuel and state

    [evalFuel k P σ ρ e] evaluates [e] by value, big step, in the state
    [σ], the environment [ρ] of immutable names and the program [P], and
    answers

    - [Value v σ']: the evaluation finished with [v] in the state [σ'];
    - [Timeout]: the fuel ran out;
    - [Stuck why]: a partial primitive failed, or a mistake of typing.

    The evaluator of lecture 9 with the state threaded through: a call
    runs the body in the state of the caller and continues in the state
    the body ends in; [read y] binds the value of [y], [write y a]
    replaces it.  Ghost arguments of a call are skipped: they are not
    run (plan, stage 1).  Atoms, conditions and the binding of
    parameters are those of lecture 9.

    Fuel decreases at every node, which is enough for an induction on
    one [k].  The primitives stuck on well-typed arguments are [get] and
    [set] out of bounds and [pop] on an empty array; Lang/EvalFacts.v
    shows that the other reasons do not happen in typed programs from
    admissible states. *)

From Stdlib Require Import String List Bool ZArith Lia.
Import ListNotations.
From Liquid.Common Require Import Result Assoc.
From Liquid.Lang Require Import Eval(eval_atom, eval_atoms, eval_cmp, eval_cond, bind_params).
From Hoare.Lang Require Import Syntax Store.

Local Open Scope Z_scope.

Fixpoint replace_nth (l : list Z) (n : nat) (v : Z) : list Z :=
  match l, n with
  | [], _ => []
  | _ :: l', O => v :: l'
  | x :: l', S n' => x :: replace_nth l' n' v
  end.

Definition in_bounds (l : list Z) (i : Z) : bool := (0 <=? i) && (i <? Z.of_nat (List.length l)).

Definition get_at (l : list Z) (i : Z) : result stuck value :=
  if in_bounds l i then Ok (VInt (nth (Z.to_nat i) l 0))
  else Err (SBounds l i (Z.of_nat (List.length l))).

Definition set_at (l : list Z) (i v : Z) : result stuck value :=
  if in_bounds l i then Ok (VArr (replace_nth l (Z.to_nat i) v))
  else Err (SBounds l i (Z.of_nat (List.length l))).

(** [pop] drops the last element. *)
Definition pop_last (l : list Z) : result stuck value :=
  match l with [] => Err SEmpty | _ => Ok (VArr (removelast l)) end.

(** The bounds as arithmetic, and the lengths after [set] and [pop]. *)
Lemma in_bounds_spec : forall l i, in_bounds l i = true <-> 0 <= i < Z.of_nat (length l).
Proof. intros l i. unfold in_bounds. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. reflexivity. Qed.

Lemma replace_nth_length : forall l n v, length (replace_nth l n v) = length l.
Proof. induction l as [|x l IH]; intros [|n] v; cbn; auto. Qed.

Lemma removelast_length : forall (l : list Z), l <> [] -> length (removelast l) = (length l - 1)%nat.
Proof. intros l H. rewrite (app_removelast_last 0 H) at 2. rewrite length_app. cbn. lia. Qed.

Definition eval_prim (p : prim) (vs : list value) : result stuck value :=
  match p, vs with
  | PAdd, [VInt a; VInt b] => Ok (VInt (a + b))
  | PSub, [VInt a; VInt b] => Ok (VInt (a - b))
  | PLength, [VArr l] => Ok (VInt (Z.of_nat (List.length l)))
  | PGet, [VArr l; VInt i] => get_at l i
  | PSet, [VArr l; VInt i; VInt v] => set_at l i v
  | PPop, [VArr l] => pop_last l
  | _, _ => Err (SType (prim_name p))
  end.

Fixpoint evalFuel (k : nat) (P : prog) (σ : store) (ρ : env) (e : expr) : answer :=
  match k with
  | O => Timeout
  | S k' =>
      match e with
      | ERet a =>
          match eval_atom ρ a with
          | Some v => Value v σ
          | None => Stuck (SType "unbound variable")
          end
      | EPrim x p args e' =>
          match eval_atoms ρ args with
          | Some vs =>
              match eval_prim p vs with
              | Ok v => evalFuel k' P σ ((x, v) :: ρ) e'
              | Err why => Stuck why
              end
          | None => Stuck (SType "unbound variable")
          end
      | ECall x f args _ e' =>
          match find_fun f P, eval_atoms ρ args with
          | Some fd, Some vs =>
              match bind_params (fd_params fd) vs with
              | Some ρf =>
                  match evalFuel k' P σ ρf (fd_body fd) with
                  | Value v σ1 => evalFuel k' P σ1 ((x, v) :: ρ) e'
                  | Timeout => Timeout
                  | Stuck why => Stuck why
                  end
              | None => Stuck (SType "arity")
              end
          | None, _ => Stuck (SType "unknown function")
          | _, None => Stuck (SType "unbound variable")
          end
      | ERead x y e' =>
          match sread σ y with
          | Ok v => evalFuel k' P σ ((x, v) :: ρ) e'
          | Err why => Stuck why
          end
      | EWrite y a e' =>
          match eval_atom ρ a with
          | Some v =>
              match swrite σ y v with
              | Ok σ1 => evalFuel k' P σ1 ρ e'
              | Err why => Stuck why
              end
          | None => Stuck (SType "unbound variable")
          end
      | EIf c e1 e2 =>
          match eval_cond ρ c with
          | Some true => evalFuel k' P σ ρ e1
          | Some false => evalFuel k' P σ ρ e2
          | None => Stuck (SType "condition")
          end
      end
  end.
