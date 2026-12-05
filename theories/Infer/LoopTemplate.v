(** * Templates of loop invariants

    A template gives some loops of a program a hole: an unknown [κ] with
    its finite list of qualifiers, the [hole] of lecture 9.  The loops
    are named [loop.j] by the numbering pass, the procedures of the
    table first, then the main command, as a template of lecture 9 names
    its function.  [instantiate] adds the unknown to the invariant
    written in the program, which stays as the fixed part:

      while b inv I do c   becomes   while b inv I ∧ κ(x₁, …, xₙ) do c

    The formal parameters of [κ] are the integer state variables
    x₁ … xₙ of Δ, in the order of Δ, and carry their names, so the
    qualifiers are written over the variables of the program: [0 ≤ i],
    [i ≤ n].  Arrays are no arguments of [κ], as in lecture 9, and
    neither are the values on entry [old.x]: a qualifier speaks of the
    current integers only; a fact about lengths comes from the fixed
    part or from R.  To replace the invariant by [κ], write [true].

    A template for a loop the program does not have, or two templates
    for one loop, are errors: nothing is dropped.  So is an unknown
    written in an invariant of the program: [apply_prog] substitutes the
    solution into the whole invariant, and a written [κ] would be
    replaced, not kept as the fixed part.  The qualifiers are checked by
    [kdecls_ok] of lecture 9, in Infer/Infer.v.

    [apply_prog] substitutes a solution for the unknowns of every
    invariant, [erase_invs] forgets the invariants: a program with holes
    filled in differs from the original in its invariants only
    ([erase_instantiate]). *)

From Stdlib Require Import String List Bool.
Import ListNotations.
From Liquid.Common Require Import Result Assoc.
From Liquid.Logic Require Import Formula.
From Liquid.Lang Require Import Typing(distinct).
From Liquid.Liquid Require Import Weaken(kdecl(..), solution, apply_sol).
From Liquid.Liquid Require Import Template(hole(..), hl_name, hl_quals).
From Hoare.Lang Require Import Syntax.
From Hoare.While Require Import Syntax Mod.

Local Open Scope string_scope.
Local Open Scope list_scope.

(** Templates by the names of the loops. *)
Definition ltspec : Type := list (string * hole).

(** ** The unknown at the head of a loop *)

Definition kformals (Δ : senv) : list (string * sort) :=
  flat_map (fun p => match snd p with TyInt => [(fst p, SInt)] | _ => [] end) Δ.

Definition kapp (Δ : senv) (k : string) : formula :=
  FKappa k (map (fun f => UInt (TVar (fst f))) (kformals Δ)).

Definition kdecl_of (Δ : senv) (h : hole) : kdecl := mkKDecl (hl_name h) (kformals Δ) (hl_quals h).

(** ** Invariants of a program *)

Fixpoint map_invs (f : string -> formula -> formula) (c : cmd) : cmd :=
  match c with
  | CWhile r lp b inv body => CWhile r lp b (f lp inv) (map_invs f body)
  | CSeq c1 c2 => CSeq (map_invs f c1) (map_invs f c2)
  | CIf b c1 c2 => CIf b (map_invs f c1) (map_invs f c2)
  | CSkip | CAssign _ _ | CSet _ _ _ | CPop _ | CCall _ _ => c
  end.

Definition map_proc_invs (f : string -> formula -> formula) (pr : wproc) : wproc :=
  mkProc (pr_name pr) (pr_pre pr) (pr_post pr) (pr_mod pr) (map_invs f (pr_body pr)).

(** [f] on the invariant of every loop, by its name. *)
Definition map_prog_invs (f : string -> formula -> formula) (W : wprog) : wprog :=
  mkWProg (w_delta W) (map (map_proc_invs f) (w_procs W)) (w_pre W) (map_invs f (w_main W)) (w_post W).

Fixpoint loop_names (c : cmd) : list string :=
  match c with
  | CWhile _ lp _ _ body => lp :: loop_names body
  | CSeq c1 c2 | CIf _ c1 c2 => loop_names c1 ++ loop_names c2
  | CSkip | CAssign _ _ | CSet _ _ _ | CPop _ | CCall _ _ => []
  end.

Definition prog_loops (W : wprog) : list string :=
  flat_map (fun pr => loop_names (pr_body pr)) (w_procs W) ++ loop_names (w_main W).

(** The invariants written in the program. *)
Definition prog_invs (W : wprog) : list formula :=
  flat_map (fun pr => invs (pr_body pr)) (w_procs W) ++ invs (w_main W).

(** ** Instantiation *)

Definition hole_inv (Δ : senv) (T : ltspec) (lp : string) (inv : formula) : formula :=
  match assoc lp T with Some h => fand inv (kapp Δ (hl_name h)) | None => inv end.

(** The program with the unknowns at the heads of its loops and the
    declarations of the unknowns, for a numbered program. *)
Definition instantiate (W : wprog) (T : ltspec) : result string (wprog * list kdecl) :=
  let* _ := require (forallb kfree (prog_invs W)) "an unknown in a written invariant" in
  let* _ := require (distinct (map fst T)) "two templates for one loop" in
  let* _ := mapM (fun e => require (memb (fst e) (prog_loops W)) ("a template for an unknown loop: " ++ fst e)%string) T in
  Ok (map_prog_invs (hole_inv (w_delta W) T) W, map (fun e => kdecl_of (w_delta W) (snd e)) T).

(** The solution substituted for the unknowns. *)
Definition apply_prog (D : list kdecl) (sol : solution) (W : wprog) : wprog :=
  map_prog_invs (fun _ inv => apply_sol D sol inv) W.

(** ** The program apart from its invariants *)

Definition erase_invs (W : wprog) : wprog := map_prog_invs (fun _ _ => ftrue) W.

Lemma erase_map_invs : forall f c, map_invs (fun _ _ => ftrue) (map_invs f c) = map_invs (fun _ _ => ftrue) c.
Proof. intros f c. induction c; cbn; congruence. Qed.

Lemma erase_map_prog_invs : forall f W, erase_invs (map_prog_invs f W) = erase_invs W.
Proof.
  intros f [Δ procs φ c ψ]. unfold erase_invs, map_prog_invs. cbn. f_equal.
  - rewrite map_map. apply map_ext. intros pr. unfold map_proc_invs. cbn. f_equal. apply erase_map_invs.
  - apply erase_map_invs.
Qed.

Lemma instantiate_ok : forall W T Wk D, instantiate W T = Ok (Wk, D) ->
  Wk = map_prog_invs (hole_inv (w_delta W) T) W /\ D = map (fun e => kdecl_of (w_delta W) (snd e)) T.
Proof.
  intros W T Wk D H. unfold instantiate in H.
  bind_in H u0 H0. bind_in H u Hu. bind_in H us Hus. injection H as <- <-. split; reflexivity.
Qed.

(** The holes filled in by a solution change only the invariants. *)
Theorem erase_instantiate : forall W T Wk D sol, instantiate W T = Ok (Wk, D) ->
  erase_invs (apply_prog D sol Wk) = erase_invs W.
Proof.
  intros W T Wk D sol H. destruct (instantiate_ok W T Wk D H) as [-> _].
  unfold apply_prog. rewrite !erase_map_prog_invs. reflexivity.
Qed.
