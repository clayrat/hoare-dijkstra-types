(** * The substitutions of the generator as chains of bindings

    Every substitution of the generator binds names to atoms, one
    [bind_atom] after another: the parameters to the arguments, the
    ghost parameters to the ghost arguments, the state variables to
    their current names, [old.x] and ν.  [bind_all L] is such a chain
    for the list [L] of the bindings, and a lookup in the chain is
    [assoc] in the list ([bind_all_int], [bind_all_bool],
    [bind_all_arr], [bind_all_miss]).

    [chain_hold]: substituting a chain in a formula in scope, under an
    environment [E], is evaluating the formula under an environment [F]
    that gives every name of the context the value of its atom in [E]
    ([view_ok], the first case), or the value it has in [E] when the
    chain does not bind it (the second).  It rests on the values of the
    atoms in the logic ([aterm_eval], [abatom_eval], [atom_len_var]);
    the formula of a condition that evaluates to [b] holds exactly when
    [b] is [true] ([cond_holds_iff]).

    The substitutions of the generator are such chains: [inst_subst],
    [bind_state], [bind_ghosts] and [call_args] are [bind_all] of the
    lists [zipb] and [stL] ([inst_subst_all], [bind_state_all],
    [bind_ghosts_all], [call_args_all]).  The contracts of HoareTy/Env.v
    ([post_hold], [pre_hold], [prim_pre_hold], [prim_post_hold]) and
    the simulation of Vc/SimRel.v rest on this module. *)

From Stdlib Require Import String List ZArith.
Import ListNotations.
From Liquid.Common Require Import Assoc.
From Liquid.Logic Require Import Formula Subst.
From Liquid.Lang Require Import Eval(eval_atom, eval_atoms, eval_cond).
From Liquid.Refine Require Import Env(hold, val_of_env, vlen_assoc, scoped, names_of_iff, names_len_iff,
  holds_agree_ctx, s_int_bind, s_bool_bind, arr_image_bind).
From Liquid.Refine Require Import Spec(aterm, abatom, bind_atom, inst_subst, len_ty, cond_formula).
From Hoare.Lang Require Import Names Syntax Store.
From Hoare.HoareTy Require Import Spec Gen.

Local Open Scope Z_scope.

(** ** Atoms in the logic *)

Lemma aterm_eval : forall E a z, eval_atom E a = Some (VInt z) -> teval (val_of_env E) (aterm a) = z.
Proof.
  intros E [x | n | b | ] z H; cbn in *; try discriminate H.
  - now rewrite H.
  - congruence.
Qed.

Lemma abatom_eval : forall E a c, eval_atom E a = Some (VBool c) -> beval (val_of_env E) (abatom a) = c.
Proof.
  intros E [x | n | b | ] c H; cbn in *; try discriminate H.
  - now rewrite H.
  - congruence.
Qed.

(** An atom of the type of an array or a list is a name. *)
Lemma atom_len_var : forall E a v T, eval_atom E a = Some v -> has_ty v T = true -> len_ty T = true ->
  exists w, a = AVar w /\ assoc w E = Some v.
Proof.
  intros E [x | n | b | ] v T H Hv HT; cbn in H.
  - eauto.
  - injection H as <-. destruct T; discriminate.
  - injection H as <-. destruct T; discriminate.
  - injection H as <-. destruct T; discriminate.
Qed.

(** The formula of a condition holds exactly when it evaluates to
    [true]: [cond_hold] of lecture 9 without the types. *)
Lemma cond_holds_iff : forall E c b, eval_cond E c = Some b -> (hold E (cond_formula c) <-> b = true).
Proof.
  intros E c b H. unfold hold. destruct c as [a | c a1 a2]; cbn in H.
  - destruct (eval_atom E a) as [[ | c' | | | ] | ] eqn:Ea; try discriminate H. injection H as <-.
    cbn. now rewrite (abatom_eval E a c' Ea).
  - destruct (eval_atom E a1) as [[z1 | | | | ] | ] eqn:E1; try discriminate H.
    destruct (eval_atom E a2) as [[z2 | | | | ] | ] eqn:E2; try discriminate H.
    injection H as <-.
    destruct c; cbn; rewrite (aterm_eval E a1 z1 E1), (aterm_eval E a2 z2 E2);
      [apply iff_sym, Z.ltb_lt | apply iff_sym, Z.leb_le | apply iff_sym, Z.eqb_eq].
Qed.

(** ** Substitutions as lists of bindings *)

Definition binds : Type := list (string * (ty * atom)).

Fixpoint bind_all (L : binds) (s : subst) : subst :=
  match L with
  | [] => s
  | (x, (T, a)) :: L' => bind_atom x T a (bind_all L' s)
  end.

Lemma bind_all_app : forall L1 L2 s, bind_all (L1 ++ L2) s = bind_all L1 (bind_all L2 s).
Proof. induction L1 as [|[x [T a]] L1 IH]; intros L2 s; cbn; [reflexivity | now rewrite IH]. Qed.

Lemma bind_all_int : forall L s y a, assoc y L = Some (TyInt, a) ->
  assoc y (s_int (bind_all L s)) = Some (aterm a).
Proof.
  induction L as [|[x [T b]] L IH]; intros s y a H; cbn in H; [discriminate H | ].
  cbn [bind_all]. rewrite s_int_bind. destruct (String.eqb y x) eqn:E.
  - injection H as -> ->. reflexivity.
  - destruct T; apply IH; exact H.
Qed.

Lemma bind_all_bool : forall L s y a, assoc y L = Some (TyBool, a) ->
  assoc y (s_bool (bind_all L s)) = Some (abatom a).
Proof.
  induction L as [|[x [T b]] L IH]; intros s y a H; cbn in H; [discriminate H | ].
  cbn [bind_all]. rewrite s_bool_bind. destruct (String.eqb y x) eqn:E.
  - injection H as -> ->. reflexivity.
  - destruct T; apply IH; exact H.
Qed.

Lemma bind_all_arr : forall L s y U w, assoc y L = Some (U, AVar w) -> len_ty U = true ->
  arr_image (bind_all L s) y = w.
Proof.
  induction L as [|[x [T b]] L IH]; intros s y U w H HU; cbn in H; [discriminate H | ].
  cbn [bind_all]. rewrite arr_image_bind. destruct (String.eqb y x) eqn:E.
  - injection H as -> ->. destruct U; try discriminate HU; reflexivity.
  - destruct T, b; eapply IH; eauto.
Qed.

Lemma bind_all_miss : forall L s y, assoc y L = None ->
  assoc y (s_int (bind_all L s)) = assoc y (s_int s) /\
  assoc y (s_bool (bind_all L s)) = assoc y (s_bool s) /\
  arr_image (bind_all L s) y = arr_image s y.
Proof.
  induction L as [|[x [T b]] L IH]; intros s y H; cbn in H; [auto | ].
  destruct (String.eqb y x) eqn:E; [discriminate H | ].
  destruct (IH s y H) as (A & B & C). cbn [bind_all].
  rewrite s_int_bind, s_bool_bind, arr_image_bind.
  repeat split; destruct T, b; rewrite ?E; assumption.
Qed.

Definition view_ok (L : binds) (E F : env) (y : string) (U : ty) : Prop :=
  (exists a v, assoc y L = Some (U, a) /\ eval_atom E a = Some v /\ has_ty v U = true /\ assoc y F = Some v)
  \/ (assoc y L = None /\ assoc y F = assoc y E).

Theorem chain_hold : forall ctx L E F p,
  scoped ctx p -> (forall y U, In (y, U) ctx -> view_ok L E F y U) ->
  (hold E (fsubst (bind_all L subst_empty) p) <-> hold F p).
Proof.
  intros ctx L E F p Hp Hv. unfold hold. rewrite holds_subst.
  apply (holds_agree_ctx ctx _ _ p Hp).
  split; [ | split]; intros y Hy.
  - apply names_of_iff in Hy. destruct (Hv y TyInt Hy) as [(a & v & HL & Ha & Hty & HF) | [HL HF]].
    + destruct v; try discriminate Hty. cbn. rewrite (bind_all_int L _ y a HL), HF. apply aterm_eval, Ha.
    + destruct (bind_all_miss L subst_empty y HL) as (A & _ & _). cbn. rewrite A, HF. reflexivity.
  - apply names_of_iff in Hy. destruct (Hv y TyBool Hy) as [(a & v & HL & Ha & Hty & HF) | [HL HF]].
    + destruct v; try discriminate Hty. cbn. rewrite (bind_all_bool L _ y a HL), HF. apply abatom_eval, Ha.
    + destruct (bind_all_miss L subst_empty y HL) as (_ & B & _). cbn. rewrite B, HF. reflexivity.
  - apply names_len_iff in Hy as (U & Hy & HU).
    destruct (Hv y U Hy) as [(a & v & HL & Ha & Hty & HF) | [HL HF]].
    + destruct (atom_len_var E a v U Ha Hty HU) as (w & -> & Hw).
      cbn [subst_val vlen]. rewrite (bind_all_arr L _ y U w HL HU).
      rewrite (vlen_assoc E w v Hw), (vlen_assoc F y v HF). reflexivity.
    + destruct (bind_all_miss L subst_empty y HL) as (_ & _ & C).
      cbn [subst_val vlen]. rewrite C. cbn. rewrite HF. reflexivity.
Qed.

(** ** The substitutions of the generator as lists *)

(** The parameters with the arguments. *)
Definition zipb (ps : list (string * ty)) (args : list atom) : binds :=
  map (fun pa => (fst (fst pa), (snd (fst pa), snd pa))) (combine ps args).

(** The state variables, renamed by [name], with their images. *)
Definition stL (Δ : senv) (name : string -> string) (img : string -> atom) : binds :=
  map (fun p => (name (fst p), (snd p, img (fst p)))) Δ.

Lemma inst_subst_all : forall ps args, inst_subst ps args = bind_all (zipb ps args) subst_empty.
Proof. induction ps as [|[x T] ps IH]; intros [|a args]; cbn; try reflexivity. now rewrite IH. Qed.

Lemma bind_state_all : forall Δ name img s, bind_state Δ name img s = bind_all (stL Δ name img) s.
Proof. induction Δ as [|[y T] Δ IH]; intros name img s; cbn; [reflexivity | now rewrite IH]. Qed.

Lemma bind_ghosts_all : forall G gs s, bind_ghosts G gs s = bind_all (zipb G (map ghost_atom gs)) s.
Proof. induction G as [|[g T] G IH]; intros [|ga gs] s; cbn; try reflexivity. now rewrite IH. Qed.

Lemma call_args_all : forall ps args G gs,
  call_args ps args G gs = bind_all (zipb G (map ghost_atom gs) ++ zipb ps args) subst_empty.
Proof. intros. unfold call_args. now rewrite bind_ghosts_all, inst_subst_all, bind_all_app. Qed.

Lemma assoc_stL : forall Δ name img y, (forall y1 y2, name y1 = name y2 -> y1 = y2) ->
  assoc (name y) (stL Δ name img) = match assoc y Δ with Some U => Some (U, img y) | None => None end.
Proof.
  induction Δ as [|[x T] Δ IH]; intros name img y Hinj; cbn; [reflexivity | ].
  destruct (String.eqb_spec (name y) (name x)) as [E | Hne].
  - apply Hinj in E. subst x. now rewrite String.eqb_refl.
  - destruct (String.eqb_spec y x) as [-> | _]; [contradiction | apply IH, Hinj].
Qed.

Lemma assoc_stL_none : forall Δ name img z, (forall y, has y Δ = true -> z <> name y) ->
  assoc z (stL Δ name img) = None.
Proof.
  induction Δ as [|[x T] Δ IH]; intros name img z H; cbn; [reflexivity | ].
  destruct (String.eqb_spec z (name x)) as [E | _].
  - exfalso. apply (H x); [unfold has; cbn; now rewrite String.eqb_refl | exact E].
  - apply IH. intros y Hy. apply H. unfold has in *. cbn. destruct (String.eqb y x); [reflexivity | exact Hy].
Qed.

Lemma assoc_stL_id : forall Δ img y,
  assoc y (stL Δ (fun y => y) img) = match assoc y Δ with Some U => Some (U, img y) | None => None end.
Proof. intros. exact (assoc_stL Δ (fun y => y) img y (fun _ _ H => H)). Qed.

Lemma assoc_stL_old : forall Δ img y,
  assoc (old_name y) (stL Δ old_name img) = match assoc y Δ with Some U => Some (U, img y) | None => None end.
Proof. intros. exact (assoc_stL Δ old_name img y old_name_inj). Qed.

Lemma assoc_zipb_none : forall ps args y, assoc y ps = None -> assoc y (zipb ps args) = None.
Proof.
  induction ps as [|[x T] ps IH]; intros [|a args] y H; cbn in *; try reflexivity.
  destruct (String.eqb y x); [discriminate H | apply IH, H].
Qed.

(** A parameter is bound to its argument, which evaluates to the value
    the parameter has in the environment of the callee. *)
Lemma assoc_zipb : forall E ps args vs y U,
  eval_atoms E args = Some vs -> vals_typed ps vs -> assoc y ps = Some U ->
  exists a v, assoc y (zipb ps args) = Some (U, a) /\ eval_atom E a = Some v /\ has_ty v U = true /\
              assoc y (bind_vals ps vs) = Some v.
Proof.
  intros E ps. induction ps as [|[x T] ps IH]; intros args vs y U He Hty Hy; [discriminate Hy | ].
  inversion Hty as [|p v ps' vs' Hv Hvs]; subst.
  destruct args as [|a args]; [discriminate He | ].
  cbn in He. destruct (eval_atom E a) as [v0 | ] eqn:Ea; [ | discriminate He].
  destruct (eval_atoms E args) as [vs0 | ] eqn:Eas; [ | discriminate He].
  injection He as <- <-. cbn in Hy |- *. destruct (String.eqb y x).
  - injection Hy as <-. exists a, v0. auto.
  - exact (IH args vs0 y U Eas Hvs Hy).
Qed.
