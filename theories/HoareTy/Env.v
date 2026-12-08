(** * Programs and the logic

    Stage 2: the contracts of the primitives agree with their semantics
    ([prim_spec_sound]), as in lecture 9: on arguments of the declared
    types that satisfy the precondition, in the valuation of the
    environment of the parameters, the primitive is not stuck, and its
    result has its type and satisfies the postcondition.  New are [set]
    and [pop]: the precondition of [set] excludes [SBounds], that of
    [pop] excludes [SEmpty], and the lengths are those of the
    postconditions.

    Stage 4 adds what the operational guarantee (Sound.v) needs of the
    logic:

    - an environment of the logic only grows ([extends] of
      Lang/Store.v), and the value
      of an atom or a condition survives;
    - every substitution of the generator is a chain of bindings of
      names to atoms ([bind_all]); substituting a chain in a formula in
      scope, under an environment [E], is evaluating the formula under
      an environment [F] that gives every name the value of its atom in
      [E] ([chain_hold]).  The instances of a postcondition and of a
      precondition are two cases of it ([post_hold], [pre_hold]), the
      contracts of the primitives two more ([prim_pre_hold],
      [prim_post_hold]): they stand for [pre_inst_hold],
      [post_inst_hold] and [ret_inst_hold] of lecture 9;
    - the classes of names — ν, parameters, ghost parameters, state
      variables, [old.x] — are disjoint ([xi_ok], [delta_outside]), so
      a lookup in the environments of a contract (Spec.v) finds the
      binding meant ([pre_env_args], [post_env_state], …);
    - the values of the ghost arguments of a call ([ghost_args_eval]),
      the hypothesis of a read ([read_hyp_hold]), the current names μ
      after a write and a call, the copies [r.y] of a call ([copies]). *)

From Stdlib Require Import String List Bool ZArith Lia.
Import ListNotations.
From Liquid.Common Require Import Result Assoc.
From Liquid.Logic Require Import Formula Subst.
From Liquid.Lang Require Import Typing(nu, tenv, atom_ty, atoms_ty, cond_ok, distinct_NoDup, ty_eqb_eq,
  args_ok_atoms_ty).
From Liquid.Lang Require Import Eval(eval_atom, eval_atoms, eval_cond, bind_params).
From Liquid.Refine Require Import Env(hold, val_of_env, vlen_assoc, scoped, names_of_iff, names_len_iff,
  holds_agree_ctx, s_int_bind, s_bool_bind, arr_image_bind, scoped_names, holds_assoc_agree,
  contract_ok_scoped).
From Liquid.Refine Require Import Spec(c_pre, c_post, aterm, abatom, bind_atom, inst_subst, res_subst,
  len_ty, cond_formula, pre_inst, post_inst, contract_ok).
From Hoare.Lang Require Import Names Syntax Store Typing Eval.
From Hoare.HoareTy Require Import Spec Gen.

Local Open Scope Z_scope.

Lemma replace_nth_length : forall l n v, length (replace_nth l n v) = length l.
Proof. induction l as [|x l IH]; intros [|n] v; cbn; auto. Qed.

Lemma removelast_length : forall (l : list Z), l <> [] -> length (removelast l) = (length l - 1)%nat.
Proof. intros l H. rewrite (app_removelast_last 0 H) at 2. rewrite length_app. cbn. lia. Qed.

Theorem prim_spec_sound : forall p vs ρp,
  Forall2 (fun v T => has_ty v T = true) vs (fst (prim_sig p)) ->
  bind_params (prim_params p) vs = Some ρp ->
  Forall (hold ρp) (c_pre (prim_contract p)) ->
  exists v, eval_prim p vs = Ok v /\ has_ty v (snd (prim_sig p)) = true /\
            hold ((nu, v) :: ρp) (c_post (prim_contract p)).
Proof.
  intros p vs ρp Hty Hb Hpre.
  destruct p; cbn in Hty;
    repeat match goal with
           | H : Forall2 _ _ (_ :: _) |- _ => inversion H; subst; clear H
           | H : Forall2 _ _ [] |- _ => inversion H; subst; clear H
           end;
    repeat match goal with v : value |- _ => destruct v; cbn in *; try discriminate end;
    cbn in Hb; injection Hb as <-.
  - eexists. split; [reflexivity | split; [reflexivity | ]]. unfold hold. cbn. reflexivity.
  - eexists. split; [reflexivity | split; [reflexivity | ]]. unfold hold. cbn. reflexivity.
  - eexists. split; [reflexivity | split; [reflexivity | ]]. unfold hold. cbn. split; [reflexivity | lia].
  - inversion Hpre as [|? ? _ Hp2]; subst. inversion Hp2 as [|? ? Hp _]; subst.
    unfold hold in Hp. cbn in Hp. destruct Hp as [Hlo Hhi].
    unfold get_at, in_bounds. rewrite (proj2 (Z.leb_le _ _) Hlo), (proj2 (Z.ltb_lt _ _) Hhi). cbn.
    eexists. split; [reflexivity | split; [reflexivity | ]]. unfold hold. reflexivity.
  - inversion Hpre as [|? ? _ Hp2]; subst. inversion Hp2 as [|? ? Hp _]; subst.
    unfold hold in Hp. cbn in Hp. destruct Hp as [Hlo Hhi].
    unfold set_at, in_bounds. rewrite (proj2 (Z.leb_le _ _) Hlo), (proj2 (Z.ltb_lt _ _) Hhi). cbn.
    eexists. split; [reflexivity | split; [reflexivity | ]]. unfold hold. cbn.
    now rewrite replace_nth_length.
  - inversion Hpre as [|? ? Hp _]; subst. unfold hold in Hp. cbn in Hp.
    destruct l as [|z l]; [cbn in Hp; lia | ].
    eexists. split; [reflexivity | split; [reflexivity | ]]. unfold hold.
    change (Z.of_nat (length (removelast (z :: l))) = Z.of_nat (length (z :: l)) - 1).
    rewrite removelast_length by discriminate. cbn [length]. lia.
Qed.

(** ** Environments that grow

    The environment of the logic only grows, by names that are fresh:
    [extends E E'] of Lang/Store.v says that [E'] keeps every binding of
    [E].  What is evaluated in [E] has the same value in [E']. *)

Lemma assoc_app : forall {A} x (l1 l2 : list (string * A)),
  assoc x (l1 ++ l2) = match assoc x l1 with Some a => Some a | None => assoc x l2 end.
Proof.
  intros A x l1 l2. induction l1 as [|[y a] l1 IH]; cbn; [reflexivity | ].
  destruct (String.eqb x y); [reflexivity | exact IH].
Qed.

Lemma assoc_app_some : forall {A} x (l1 l2 : list (string * A)) a,
  assoc x l1 = Some a -> assoc x (l1 ++ l2) = Some a.
Proof. intros A x l1 l2 a H. rewrite assoc_app, H. reflexivity. Qed.

Lemma extends_app : forall {A} (E C : list (string * A)),
  (forall z, assoc z C <> None -> assoc z E = None) -> extends E (C ++ E).
Proof.
  intros A E C H z v Hz. rewrite assoc_app. destruct (assoc z C) eqn:Ez; [ | exact Hz].
  exfalso. rewrite (H z) in Hz by congruence. discriminate Hz.
Qed.

Lemma eval_atom_ext : forall E E' a v, extends E E' -> eval_atom E a = Some v -> eval_atom E' a = Some v.
Proof.
  intros E E' [x | z | b | ] v H Ha; cbn in *; try exact Ha.
  exact (H x v Ha).
Qed.

Lemma eval_atoms_ext : forall E E' args vs, extends E E' -> eval_atoms E args = Some vs ->
  eval_atoms E' args = Some vs.
Proof.
  intros E E' args. induction args as [|a args IH]; intros vs H Ha; cbn in *; [exact Ha | ].
  destruct (eval_atom E a) as [v | ] eqn:Ea; [ | discriminate Ha].
  destruct (eval_atoms E args) as [vs' | ] eqn:Eas; [ | discriminate Ha].
  rewrite (eval_atom_ext E E' a v H Ea), (IH vs' H eq_refl). exact Ha.
Qed.

Lemma eval_cond_ext : forall E E' c b, extends E E' -> eval_cond E c = Some b -> eval_cond E' c = Some b.
Proof.
  intros E E' [a | c a1 a2] b H Hc; cbn in *.
  - destruct (eval_atom E a) as [v | ] eqn:Ea; [ | discriminate Hc].
    rewrite (eval_atom_ext E E' a v H Ea). exact Hc.
  - destruct (eval_atom E a1) as [v1 | ] eqn:E1; [ | discriminate Hc].
    destruct (eval_atom E a2) as [v2 | ] eqn:E2; [ | destruct v1; discriminate Hc].
    rewrite (eval_atom_ext E E' a1 v1 H E1), (eval_atom_ext E E' a2 v2 H E2). exact Hc.
Qed.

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

(** ** Substitutions as lists of bindings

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
    chain does not bind it (the second). *)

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

Lemma bind_atom_all : forall x T a s, bind_atom x T a s = bind_all [(x, (T, a))] s.
Proof. reflexivity. Qed.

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

Lemma assoc_zipb_none : forall ps args y, assoc y ps = None -> assoc y (zipb ps args) = None.
Proof.
  induction ps as [|[x T] ps IH]; intros [|a args] y H; cbn in *; try reflexivity.
  destruct (String.eqb y x); [discriminate H | apply IH, H].
Qed.

Lemma assoc_bind_vals_none : forall ps vs y, assoc y ps = None -> assoc y (bind_vals ps vs) = None.
Proof.
  induction ps as [|[x T] ps IH]; intros [|v vs] y H; cbn in *; try reflexivity.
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

Lemma assoc_bind_vals : forall ps vs y U, vals_typed ps vs -> assoc y ps = Some U ->
  exists v, assoc y (bind_vals ps vs) = Some v /\ has_ty v U = true.
Proof.
  intros ps vs y U H. induction H as [|[x T] v ps vs Hv _ IH]; intros Hy; cbn in *; [discriminate Hy | ].
  destruct (String.eqb y x); [injection Hy as <-; eauto | exact (IH Hy)].
Qed.

Lemma bind_params_vals : forall ps vs ρ, bind_params ps vs = Some ρ -> ρ = bind_vals ps vs.
Proof.
  induction ps as [|[x T] ps IH]; intros [|v vs] ρ H; cbn in H; try discriminate H.
  - injection H as <-. reflexivity.
  - destruct (bind_params ps vs) as [ρ' | ] eqn:E; [ | discriminate H]. injection H as <-.
    cbn. f_equal. exact (IH vs ρ' E).
Qed.

(** ** The state in an environment *)

(** The values of the variables of Δ in a state. *)
Definition state_env (Δ : senv) (σ : store) : env :=
  flat_map (fun p => match assoc (fst p) σ with Some v => [(fst p, v)] | None => [] end) Δ.

Lemma assoc_state_env : forall Δ σ y, assoc y (state_env Δ σ) = if has y Δ then assoc y σ else None.
Proof.
  induction Δ as [|[x T] Δ IH]; intros σ y; [reflexivity | ].
  cbn [state_env flat_map fst]. rewrite assoc_app. fold (state_env Δ σ). rewrite IH.
  unfold has at 2. cbn [assoc].
  destruct (String.eqb_spec y x) as [-> | Hne].
  - destruct (assoc x σ) as [v | ] eqn:Ex; cbn; [now rewrite String.eqb_refl | ].
    destruct (has x Δ); reflexivity.
  - destruct (assoc x σ) as [v | ]; cbn; [rewrite (proj2 (String.eqb_neq y x) Hne) | ]; reflexivity.
Qed.

Lemma old_name_inj : forall y1 y2, old_name y1 = old_name y2 -> y1 = y2.
Proof. intros y1 y2 H. unfold old_name, dotted in H. cbn in H. now injection H. Qed.

Lemma assoc_old_env : forall σ y, assoc (old_name y) (old_env σ) = assoc y σ.
Proof.
  induction σ as [|[x v] σ IH]; intros y; cbn; [reflexivity | ].
  destruct (String.eqb_spec (old_name y) (old_name x)) as [E | Hne].
  - apply old_name_inj in E. subst. now rewrite String.eqb_refl.
  - destruct (String.eqb_spec y x) as [-> | _]; [contradiction | apply IH].
Qed.

Lemma assoc_old_env_plain : forall σ z, plain z = true -> assoc z (old_env σ) = None.
Proof.
  induction σ as [|[x v] σ IH]; intros z Hz; [reflexivity | ].
  cbn [old_env map fst snd assoc]. fold (old_env σ).
  destruct (String.eqb_spec z (old_name x)) as [-> | _]; [ | apply IH, Hz].
  unfold old_name in Hz. rewrite plain_dotted in Hz. discriminate Hz.
Qed.

(** ** The classes of names

    The names of a formula are parameters, ghost parameters, state
    variables, [old.x] and ν; the forms of stage 0 keep them apart. *)

Lemma nu_plain : plain nu = true.
Proof. reflexivity. Qed.

Lemma var_ok_parts : forall y, var_ok y = true -> plain y = true /\ reserved y = false /\ var_name y = true.
Proof.
  intros y H. unfold var_ok in H. apply andb_prop in H as [H1 H2]. apply negb_true_iff in H2.
  split; [ | split; assumption]. unfold var_name in H1. apply andb_prop in H1. tauto.
Qed.

Lemma var_ok_not_nu : forall y, var_ok y = true -> y <> nu.
Proof. intros y H ->. destruct (var_ok_parts nu H) as (_ & H2 & _). discriminate H2. Qed.

Lemma delta_var_ok : forall Δ y U, delta_ok Δ = true -> assoc y Δ = Some U -> var_ok y = true.
Proof.
  intros Δ y U H Hy. unfold delta_ok in H. apply andb_prop in H as [_ H]. rewrite forallb_forall in H.
  specialize (H (y, U) (assoc_some_In _ _ _ Hy)). cbn in H. apply andb_prop in H. tauto.
Qed.

Lemma params_ok_parts : forall Δ ps, params_ok Δ ps = true ->
  NoDup (map fst ps) /\ forall y U, assoc y ps = Some U -> var_ok y = true /\ assoc y Δ = None.
Proof.
  intros Δ ps H. unfold params_ok in H. apply andb_prop in H as [H1 H2].
  split; [exact (distinct_NoDup _ H1) | ]. intros y U Hy. rewrite forallb_forall in H2.
  specialize (H2 (y, U) (assoc_some_In _ _ _ Hy)). cbn in H2.
  apply andb_prop in H2 as [H2 _]. apply andb_prop in H2 as [Hv Hd].
  apply negb_true_iff, has_false in Hd. auto.
Qed.

Lemma ghosts_ok_parts : forall Δ G, ghosts_ok Δ G = true ->
  NoDup (map fst G) /\ forall g U, assoc g G = Some U -> exists y, classify g = KGh y /\ assoc y Δ = Some U.
Proof.
  intros Δ G H. unfold ghosts_ok in H. apply andb_prop in H as [H1 H2].
  split; [exact (distinct_NoDup _ H1) | ]. intros g U Hg. rewrite forallb_forall in H2.
  specialize (H2 (g, U) (assoc_some_In _ _ _ Hg)). cbn in H2.
  destruct (classify g) as [ | | | | | | | y | ]; try discriminate H2.
  destruct (assoc y Δ) as [T | ] eqn:Ey; [ | discriminate H2]. apply ty_eqb_eq in H2. subst T. eauto.
Qed.

(** ** The environments of a contract *)

Lemma pre_env_args : forall ps vs G gvs σ y w,
  assoc y (bind_vals ps vs ++ bind_vals G gvs) = Some w -> assoc y (pre_env ps vs G gvs σ) = Some w.
Proof. intros. unfold pre_env. rewrite app_assoc. now apply assoc_app_some. Qed.

Lemma pre_env_state : forall ps vs G gvs σ y, assoc y ps = None -> assoc y G = None ->
  assoc y (pre_env ps vs G gvs σ) = assoc y σ.
Proof.
  intros ps vs G gvs σ y H1 H2. unfold pre_env.
  now rewrite !assoc_app, (assoc_bind_vals_none ps vs y H1), (assoc_bind_vals_none G gvs y H2).
Qed.

Lemma post_env_args : forall ps vs G gvs v σ σ' y w, y <> nu ->
  assoc y (bind_vals ps vs ++ bind_vals G gvs) = Some w -> assoc y (post_env ps vs G gvs v σ σ') = Some w.
Proof.
  intros. unfold post_env. rewrite assoc_cons_neq by assumption. rewrite app_assoc. now apply assoc_app_some.
Qed.

Lemma post_env_state : forall ps vs G gvs v σ σ' y, y <> nu -> assoc y ps = None -> assoc y G = None ->
  plain y = true -> assoc y (post_env ps vs G gvs v σ σ') = assoc y σ'.
Proof.
  intros ps vs G gvs v σ σ' y Hn H1 H2 Hp. unfold post_env. rewrite assoc_cons_neq by exact Hn.
  now rewrite !assoc_app, (assoc_bind_vals_none ps vs y H1), (assoc_bind_vals_none G gvs y H2),
    (assoc_old_env_plain σ y Hp).
Qed.

Lemma post_env_old : forall ps vs G gvs v σ σ' y w,
  assoc (old_name y) ps = None -> assoc (old_name y) G = None -> assoc y σ = Some w ->
  assoc (old_name y) (post_env ps vs G gvs v σ σ') = Some w.
Proof.
  intros ps vs G gvs v σ σ' y w H1 H2 Hy. unfold post_env.
  rewrite assoc_cons_neq by (intros E; pose proof nu_plain as Hp; rewrite <- E in Hp;
                              unfold old_name in Hp; rewrite plain_dotted in Hp; discriminate Hp).
  now rewrite !assoc_app, (assoc_bind_vals_none ps vs _ H1), (assoc_bind_vals_none G gvs _ H2),
    assoc_old_env, Hy.
Qed.

(** ** The names of a contract outside the state

    A parameter or a ghost parameter is not ν, not a state variable and
    not [old.y] of one. *)

Definition xi_ok (Δ : senv) (z : string) : Prop :=
  z <> nu /\ assoc z Δ = None /\ forall y, assoc y Δ <> None -> z <> old_name y.

Lemma delta_plain : forall Δ y, delta_ok Δ = true -> assoc y Δ <> None ->
  plain y = true /\ var_name y = true /\ y <> nu.
Proof.
  intros Δ y H Hy. destruct (assoc y Δ) as [U | ] eqn:E; [ | contradiction].
  pose proof (delta_var_ok Δ y U H E) as Hv. destruct (var_ok_parts y Hv) as (Hp & _ & Hn).
  repeat split; auto. exact (var_ok_not_nu y Hv).
Qed.

Lemma old_not_plain : forall y, plain (old_name y) = false.
Proof. intros y. unfold old_name. apply plain_dotted. Qed.

Lemma old_not_nu : forall y, old_name y <> nu.
Proof. intros y E. pose proof (old_not_plain y) as H. rewrite E in H. discriminate H. Qed.

Lemma param_xi : forall Δ ps z U, params_ok Δ ps = true -> assoc z ps = Some U -> xi_ok Δ z /\ plain z = true.
Proof.
  intros Δ ps z U Hps Hz. destruct (params_ok_parts Δ ps Hps) as (_ & H).
  destruct (H z U Hz) as (Hv & Hd). destruct (var_ok_parts z Hv) as (Hp & _ & _).
  split; [ | exact Hp]. split; [exact (var_ok_not_nu z Hv) | split; [exact Hd | ]].
  intros y _ ->. rewrite old_not_plain in Hp. discriminate Hp.
Qed.

Lemma ghost_xi : forall Δ G g U, delta_ok Δ = true -> ghosts_ok Δ G = true -> assoc g G = Some U ->
  xi_ok Δ g /\ plain g = false.
Proof.
  intros Δ G g U HΔ HG Hg. destruct (ghosts_ok_parts Δ G HG) as (_ & H).
  destruct (H g U Hg) as (y0 & Hc & _).
  assert (Hp : plain g = false).
  { destruct (plain g) eqn:E; [ | reflexivity]. rewrite (classify_plain g E) in Hc. discriminate Hc. }
  split; [ | exact Hp]. split; [ | split].
  - intros ->. rewrite nu_plain in Hp. discriminate Hp.
  - destruct (assoc g Δ) as [T | ] eqn:E; [ | reflexivity].
    destruct (delta_plain Δ g HΔ) as (Hp' & _); [congruence | ]. congruence.
  - intros y Hy ->. destruct (delta_plain Δ y HΔ Hy) as (_ & Hn & _).
    rewrite (classify_old y Hn) in Hc. discriminate Hc.
Qed.

Lemma assoc_stL_id : forall Δ img y,
  assoc y (stL Δ (fun y => y) img) = match assoc y Δ with Some U => Some (U, img y) | None => None end.
Proof. intros. exact (assoc_stL Δ (fun y => y) img y (fun _ _ H => H)). Qed.

Lemma assoc_stL_old : forall Δ img y,
  assoc (old_name y) (stL Δ old_name img) = match assoc y Δ with Some U => Some (U, img y) | None => None end.
Proof. intros. exact (assoc_stL Δ old_name img y old_name_inj). Qed.

Lemma call_args_all : forall ps args G gs,
  call_args ps args G gs = bind_all (zipb G (map ghost_atom gs) ++ zipb ps args) subst_empty.
Proof. intros. unfold call_args. now rewrite bind_ghosts_all, inst_subst_all, bind_all_app. Qed.

(** ** A postcondition and a precondition under their substitutions

    [post_hold]: the instance of a postcondition [q] over ν, the names
    Ξ, the state and [old.x], under [E], is [q] under an environment
    [F] that gives ν the value of the result atom, a state variable the
    value of its image [img1], [old.x] the value of the image [img2] of
    [x], and the names of Ξ what the rest [Lr] of the chain says. *)

Lemma post_hold : forall Δ Ξ Lr T a0 img1 img2 E F q v,
  delta_ok Δ = true ->
  (forall z, In z (map fst Ξ) -> xi_ok Δ z) ->
  scoped ((nu, T) :: Ξ ++ Δ ++ old_ctx Δ) q ->
  eval_atom E a0 = Some v -> has_ty v T = true -> assoc nu F = Some v ->
  (forall y U, In (y, U) Ξ -> view_ok Lr E F y U) ->
  (forall y U, assoc y Δ = Some U ->
     exists w, eval_atom E (img1 y) = Some w /\ has_ty w U = true /\ assoc y F = Some w) ->
  (forall y U, assoc y Δ = Some U ->
     exists w, eval_atom E (img2 y) = Some w /\ has_ty w U = true /\ assoc (old_name y) F = Some w) ->
  (hold E (fsubst (bind_atom nu T a0 (bind_state Δ (fun y => y) img1
                    (bind_state Δ old_name img2 (bind_all Lr subst_empty)))) q) <-> hold F q).
Proof.
  intros Δ Ξ Lr T a0 img1 img2 E F q v HΔ HΞ Hq Ha0 Hv HF HvΞ H1 H2.
  set (L1 := stL Δ (fun y => y) img1). set (L2 := stL Δ old_name img2).
  assert (Es : bind_atom nu T a0 (bind_state Δ (fun y => y) img1
                 (bind_state Δ old_name img2 (bind_all Lr subst_empty)))
               = bind_all ((nu, (T, a0)) :: L1 ++ L2 ++ Lr) subst_empty).
  { cbn [bind_all]. rewrite !bind_all_app, !bind_state_all. reflexivity. }
  rewrite Es. apply (chain_hold _ _ E F q Hq).
  pose proof (delta_ok_nodup Δ HΔ) as Hnd.
  intros y U Hy.
  destruct Hy as [Hy | Hy]; [ | apply in_app_or in Hy as [Hy | Hy]; [ | apply in_app_or in Hy as [Hy | Hy]]].
  - injection Hy as <- <-. left. exists a0, v. repeat split; auto.
  - destruct (HΞ y (in_map fst _ _ Hy)) as (Hn & Hd & Ho).
    assert (HL : assoc y ((nu, (T, a0)) :: L1 ++ L2 ++ Lr) = assoc y Lr).
    { rewrite assoc_cons_neq by exact Hn. rewrite !assoc_app.
      unfold L1, L2. rewrite (assoc_stL_none Δ (fun y => y) img1 y), (assoc_stL_none Δ old_name img2 y).
      - reflexivity.
      - intros y' Hy'. apply Ho, has_assoc, Hy'.
      - intros y' Hy' ->. apply (has_assoc _ _ Hy'), Hd. }
    destruct (HvΞ y U Hy) as [(a & w & HLr & Ha & Hw & HFy) | [HLr HFy]].
    + left. exists a, w. rewrite HL. auto.
    + right. rewrite HL. auto.
  - pose proof (nodup_in_assoc Δ y U Hnd Hy) as Ey.
    destruct (H1 y U Ey) as (w & Hw1 & Hw2 & Hw3).
    destruct (delta_plain Δ y HΔ) as (_ & _ & Hn); [congruence | ].
    left. exists (img1 y), w. repeat split; auto.
    rewrite assoc_cons_neq by exact Hn. apply assoc_app_some.
    unfold L1. rewrite assoc_stL_id, Ey. reflexivity.
  - unfold old_ctx in Hy. apply in_map_iff in Hy as ([y0 U0] & E0 & Hy0). cbn [fst snd] in E0.
    injection E0 as <- <-.
    pose proof (nodup_in_assoc Δ y0 U0 Hnd Hy0) as Ey.
    destruct (H2 y0 U0 Ey) as (w & Hw1 & Hw2 & Hw3).
    left. exists (img2 y0), w. repeat split; auto.
    rewrite assoc_cons_neq by apply old_not_nu. rewrite assoc_app.
    unfold L1. rewrite (assoc_stL_none Δ (fun y => y) img1 (old_name y0)).
    + apply assoc_app_some. unfold L2. rewrite assoc_stL_old, Ey. reflexivity.
    + intros y' Hy' E'. destruct (delta_plain Δ y' HΔ (has_assoc _ _ Hy')) as (Hp & _).
      rewrite <- E', old_not_plain in Hp. discriminate Hp.
Qed.

Lemma pre_hold : forall Δ Ξ Lr img1 E F q,
  delta_ok Δ = true ->
  (forall z, In z (map fst Ξ) -> assoc z Δ = None) ->
  scoped (Ξ ++ Δ) q ->
  (forall y U, In (y, U) Ξ -> view_ok Lr E F y U) ->
  (forall y U, assoc y Δ = Some U ->
     exists w, eval_atom E (img1 y) = Some w /\ has_ty w U = true /\ assoc y F = Some w) ->
  (hold E (fsubst (bind_state Δ (fun y => y) img1 (bind_all Lr subst_empty)) q) <-> hold F q).
Proof.
  intros Δ Ξ Lr img1 E F q HΔ HΞ Hq HvΞ H1.
  rewrite bind_state_all, <- bind_all_app. apply (chain_hold _ _ E F q Hq).
  pose proof (delta_ok_nodup Δ HΔ) as Hnd.
  intros y U Hy. apply in_app_or in Hy as [Hy | Hy].
  - pose proof (HΞ y (in_map fst _ _ Hy)) as Hd.
    assert (HL : assoc y (stL Δ (fun y => y) img1 ++ Lr) = assoc y Lr).
    { rewrite assoc_app, (assoc_stL_none Δ (fun y => y) img1 y); [reflexivity | ].
      intros y' Hy' ->. apply (has_assoc _ _ Hy'), Hd. }
    destruct (HvΞ y U Hy) as [(a & w & HLr & Ha & Hw & HFy) | [HLr HFy]].
    + left. exists a, w. rewrite HL. auto.
    + right. rewrite HL. auto.
  - pose proof (nodup_in_assoc Δ y U Hnd Hy) as Ey.
    destruct (H1 y U Ey) as (w & Hw1 & Hw2 & Hw3).
    left. exists (img1 y), w. repeat split; auto.
    apply assoc_app_some. rewrite assoc_stL_id, Ey. reflexivity.
Qed.

(** The parameters and the ghost parameters of a callee: bound by the
    chain to the arguments, whose values are theirs in [F]. *)
Lemma call_args_view : forall Δ ps G args gs vs gvs E F,
  delta_ok Δ = true -> params_ok Δ ps = true -> ghosts_ok Δ G = true ->
  eval_atoms E args = Some vs -> vals_typed ps vs ->
  eval_atoms E (map ghost_atom gs) = Some gvs -> vals_typed G gvs ->
  (forall y w, y <> nu -> assoc y (bind_vals ps vs ++ bind_vals G gvs) = Some w -> assoc y F = Some w) ->
  forall y U, In (y, U) (ps ++ G) -> view_ok (zipb G (map ghost_atom gs) ++ zipb ps args) E F y U.
Proof.
  intros Δ ps G args gs vs gvs E F HΔ Hps HG Hargs Hvs Hgs Hgvs HF y U Hy.
  destruct (params_ok_parts Δ ps Hps) as (Hnp & _). destruct (ghosts_ok_parts Δ G HG) as (Hng & _).
  apply in_app_or in Hy as [Hy | Hy].
  - pose proof (nodup_in_assoc ps y U Hnp Hy) as Ey.
    destruct (param_xi Δ ps y U Hps Ey) as ((Hn & _) & Hp).
    assert (EG : assoc y G = None).
    { destruct (assoc y G) as [T | ] eqn:Ez; [ | reflexivity].
      destruct (ghost_xi Δ G y T HΔ HG Ez) as (_ & Hp'). congruence. }
    destruct (assoc_zipb E ps args vs y U Hargs Hvs Ey) as (a & v & HL & Ha & Hv & Hb).
    left. exists a, v. repeat split; auto.
    + rewrite assoc_app, (assoc_zipb_none G _ y EG). exact HL.
    + apply HF; [exact Hn | ]. apply assoc_app_some, Hb.
  - pose proof (nodup_in_assoc G y U Hng Hy) as Ey.
    destruct (ghost_xi Δ G y U HΔ HG Ey) as ((Hn & _) & Hp).
    assert (EP : assoc y ps = None).
    { destruct (assoc y ps) as [T | ] eqn:Ez; [ | reflexivity].
      destruct (param_xi Δ ps y T Hps Ez) as (_ & Hp'). congruence. }
    destruct (assoc_zipb E G (map ghost_atom gs) gvs y U Hgs Hgvs Ey) as (a & v & HL & Ha & Hv & Hb).
    left. exists a, v. repeat split; auto.
    + apply assoc_app_some, HL.
    + apply HF; [exact Hn | ]. rewrite assoc_app, (assoc_bind_vals_none ps vs y EP). exact Hb.
Qed.

Lemma params_ghosts_xi : forall Δ ps G, delta_ok Δ = true -> params_ok Δ ps = true -> ghosts_ok Δ G = true ->
  forall z, In z (map fst (ps ++ G)) -> xi_ok Δ z.
Proof.
  intros Δ ps G HΔ Hps HG z Hz. rewrite map_app in Hz. apply in_app_or in Hz as [Hz | Hz].
  - destruct (assoc_In_some _ _ Hz) as (U & E). exact (proj1 (param_xi Δ ps z U Hps E)).
  - destruct (assoc_In_some _ _ Hz) as (U & E). exact (proj1 (ghost_xi Δ G z U HΔ HG E)).
Qed.

(** The values of the ghost arguments of a call: [old.y] is the value
    of [y] on entry, kept under the name [y]; a ghost parameter of the
    caller is its own name. *)
Lemma ghost_args_eval : forall Δ inproc G E,
  (forall y U, assoc y Δ = Some U -> exists w, assoc y E = Some w /\ has_ty w U = true) ->
  (forall g U, assoc g G = Some U -> exists w, assoc g E = Some w /\ has_ty w U = true) ->
  forall gs H, ghost_args_ok Δ inproc G gs H = true ->
  exists gvs, eval_atoms E (map ghost_atom gs) = Some gvs /\ vals_typed H gvs.
Proof.
  intros Δ inproc G E HΔ HG. induction gs as [|g gs IH]; intros [|[h T] H] Hok; cbn in Hok; try discriminate Hok.
  - exists []. split; [reflexivity | constructor].
  - apply andb_prop in Hok as [Hg Hok].
    destruct (ghost_arg_ty Δ inproc G g) as [U | ] eqn:Eg; [ | discriminate Hg]. apply ty_eqb_eq in Hg. subst U.
    destruct (IH H Hok) as (gvs & Egs & Hgvs).
    assert (Hv : exists w, eval_atom E (ghost_atom g) = Some w /\ has_ty w T = true).
    { unfold ghost_arg_ty in Eg. unfold ghost_atom.
      destruct (classify g) as [ | | | | | | y | y | ]; try discriminate Eg.
      - destruct inproc; [ | discriminate Eg]. exact (HΔ y T Eg).
      - exact (HG g T Eg). }
    destruct Hv as (w & Ew & Hw). exists (w :: gvs). split.
    + cbn [map eval_atoms]. rewrite Ew, Egs. reflexivity.
    + constructor; [exact Hw | exact Hgvs].
Qed.

(** The hypothesis of a read. *)
Lemma read_hyp_hold : forall E T x a v, eval_atom E a = Some v -> assoc x E = Some v -> hold E (read_hyp T x a).
Proof.
  intros E T x a v Ha Hx. unfold read_hyp, hold.
  destruct T; try reflexivity.
  - destruct a as [w | n | b | ]; cbn in Ha |- *.
    + rewrite Hx, Ha. reflexivity.
    + injection Ha as <-. rewrite Hx. reflexivity.
    + injection Ha as <-. rewrite Hx. reflexivity.
    + injection Ha as <-. rewrite Hx. reflexivity.
  - destruct a as [w | n | b | ]; try reflexivity. cbn in Ha.
    change (vlen (val_of_env E) x = vlen (val_of_env E) w).
    rewrite (vlen_assoc E x v Hx), (vlen_assoc E w v Ha). reflexivity.
Qed.

(** A formula over names bound in [E] holds in every extension of [E]. *)
Lemma hold_ext : forall ctx E E' q, scoped ctx q -> (forall y, In y (map fst ctx) -> assoc y E <> None) ->
  extends E E' -> (hold E q <-> hold E' q).
Proof.
  intros ctx E E' q Hq Hb Hext. apply holds_assoc_agree. intros y Hy. symmetry.
  apply (extends_assoc E E' y Hext), Hb, (scoped_names ctx q Hq y Hy).
Qed.

(** ** The primitives under their substitutions *)

Lemma prim_facts : forall p,
  NoDup (map fst (prim_params p)) /\ ~ In nu (map fst (prim_params p)) /\
  map snd (prim_params p) = fst (prim_sig p) /\
  contract_ok [] (prim_params p) (snd (prim_sig p)) (prim_contract p) = true.
Proof.
  intros p. repeat split.
  - apply distinct_NoDup. destruct p; reflexivity.
  - destruct p; cbn; intuition discriminate.
  - destruct p; reflexivity.
  - destruct p; reflexivity.
Qed.

Lemma prim_hit : forall p E args vs y U,
  eval_atoms E args = Some vs -> vals_typed (prim_params p) vs -> In (y, U) (prim_params p) ->
  exists a v, assoc y (zipb (prim_params p) args) = Some (U, a) /\ eval_atom E a = Some v /\
              has_ty v U = true /\ assoc y (bind_vals (prim_params p) vs) = Some v.
Proof.
  intros p E args vs y U Hargs Hvs Hy. destruct (prim_facts p) as (Hnd & _).
  pose proof (nodup_in_assoc _ y U Hnd Hy) as Ey.
  exact (assoc_zipb E _ args vs y U Hargs Hvs Ey).
Qed.

(** The precondition of a primitive, proved at the call, holds of the
    arguments. *)
Lemma prim_pre_hold : forall p E args vs,
  eval_atoms E args = Some vs -> vals_typed (prim_params p) vs ->
  hold E (pre_inst (prim_contract p) (prim_params p) args) ->
  Forall (hold (bind_vals (prim_params p) vs)) (c_pre (prim_contract p)).
Proof.
  intros p E args vs Hargs Hvs H. destruct (prim_facts p) as (_ & _ & _ & Hc).
  destruct (contract_ok_scoped _ _ _ Hc) as (Hpre & _).
  unfold pre_inst, hold in H. apply holds_fconj in H. rewrite Forall_map in H.
  rewrite Forall_forall in H, Hpre |- *. intros q Hq. specialize (H q Hq). rewrite inst_subst_all in H.
  refine (proj1 (chain_hold (prim_params p) (zipb (prim_params p) args) E (bind_vals (prim_params p) vs) q
                   (Hpre q Hq) _) H).
  intros y U Hy. left. exact (prim_hit p E args vs y U Hargs Hvs Hy).
Qed.

(** The postcondition of a primitive, true of the result, holds of the
    name the result is bound to. *)
Lemma prim_post_hold : forall p E args vs x v,
  eval_atoms E args = Some vs -> vals_typed (prim_params p) vs ->
  assoc x E = Some v -> has_ty v (snd (prim_sig p)) = true ->
  hold ((nu, v) :: bind_vals (prim_params p) vs) (c_post (prim_contract p)) ->
  hold E (post_inst (prim_contract p) (prim_params p) (snd (prim_sig p)) args x).
Proof.
  intros p E args vs x v Hargs Hvs Hx Hv H. destruct (prim_facts p) as (_ & Hnu & _ & Hc).
  destruct (contract_ok_scoped _ _ _ Hc) as (_ & Hpost).
  unfold post_inst, res_subst. rewrite inst_subst_all.
  change (bind_atom nu (snd (prim_sig p)) (AVar x) (bind_all (zipb (prim_params p) args) subst_empty))
    with (bind_all ((nu, (snd (prim_sig p), AVar x)) :: zipb (prim_params p) args) subst_empty).
  refine (proj2 (chain_hold _ ((nu, (snd (prim_sig p), AVar x)) :: zipb (prim_params p) args) E
                   ((nu, v) :: bind_vals (prim_params p) vs) _ Hpost _) H).
  intros y U Hy. apply in_app_or in Hy as [Hy | Hy].
  - assert (Hn : y <> nu) by (intros ->; apply Hnu; exact (in_map fst _ _ Hy)).
    destruct (prim_hit p E args vs y U Hargs Hvs Hy) as (a & w & HL & Ha & Hw & Hb).
    left. exists a, w. rewrite !assoc_cons_neq by exact Hn. auto.
  - destruct Hy as [Hy | []]. injection Hy as <- <-.
    left. exists (AVar x), v. rewrite !assoc_cons_eq. auto.
Qed.

(** ** The two environments of a run

    The evaluator keeps the environment ρ of the [let] names; the proof
    keeps an environment of the logic that agrees with ρ on the typed
    names, so a typed atom has one value in both. *)

Lemma atom_agree : forall (Γ : tenv) ρ E a T, (forall x, assoc x Γ <> None -> assoc x E = assoc x ρ) ->
  atom_ty Γ a = Some T -> eval_atom E a = eval_atom ρ a.
Proof. intros Γ ρ E [x | n | b | ] T H Ha; cbn in *; try reflexivity. apply H. congruence. Qed.

Lemma atoms_agree : forall (Γ : tenv) ρ E args Ts, (forall x, assoc x Γ <> None -> assoc x E = assoc x ρ) ->
  atoms_ty Γ args = Some Ts -> eval_atoms E args = eval_atoms ρ args.
Proof.
  intros Γ ρ E args. induction args as [|a args IH]; intros Ts H Ha; cbn in *; [reflexivity | ].
  destruct (atom_ty Γ a) as [T | ] eqn:Ea; [ | discriminate Ha].
  destruct (atoms_ty Γ args) as [Ts' | ] eqn:Eas; [ | discriminate Ha].
  now rewrite (atom_agree Γ ρ E a T H Ea), (IH Ts' H eq_refl).
Qed.

Lemma cond_agree : forall (Γ : tenv) ρ E c, (forall x, assoc x Γ <> None -> assoc x E = assoc x ρ) ->
  cond_ok Γ c = true -> eval_cond E c = eval_cond ρ c.
Proof.
  intros Γ ρ E [a | c a1 a2] H Hc; cbn in Hc; apply args_ok_atoms_ty in Hc; cbn in Hc |- *.
  - destruct (atom_ty Γ a) as [T | ] eqn:Ea; [ | discriminate Hc]. now rewrite (atom_agree Γ ρ E a T H Ea).
  - destruct (atom_ty Γ a1) as [T1 | ] eqn:E1; [ | discriminate Hc].
    destruct (atom_ty Γ a2) as [T2 | ] eqn:E2; [ | discriminate Hc].
    now rewrite (atom_agree Γ ρ E a1 T1 H E1), (atom_agree Γ ρ E a2 T2 H E2).
Qed.

Lemma assoc_cons_weak : forall {A} (l : list (string * A)) x a z,
  assoc z l <> None -> assoc z ((x, a) :: l) <> None.
Proof. intros A l x a z H. cbn. destruct (String.eqb z x); [discriminate | exact H]. Qed.

(** ** The current names *)

Lemma cur_get_set_eq : forall μ y a, cur_get (cur_set μ y a) y = a.
Proof. intros. unfold cur_get, cur_set. now rewrite assoc_cons_eq. Qed.

Lemma cur_get_set_neq : forall μ y a z, z <> y -> cur_get (cur_set μ y a) z = cur_get μ z.
Proof. intros. unfold cur_get, cur_set. now rewrite assoc_cons_neq. Qed.

Lemma cur_get_call_in : forall μ r X y, In y X -> cur_get (cur_call μ r X) y = AVar (copy_name r y).
Proof.
  intros μ r X y H. unfold cur_get, cur_call.
  pose proof (assoc_map_In (fun y => AVar (copy_name r y)) y X H) as E. cbn beta in E.
  now rewrite assoc_app, E.
Qed.

Lemma cur_get_call_out : forall μ r X y, ~ In y X -> cur_get (cur_call μ r X) y = cur_get μ y.
Proof.
  intros μ r X y H. unfold cur_get, cur_call.
  pose proof (assoc_map_not_In (fun y => AVar (copy_name r y)) y X H) as E. cbn beta in E.
  now rewrite assoc_app, E.
Qed.

(** ** The copies of a call

    After [let x = f(…)] the variables of [modifies] bear the names
    [x.y]: the environment of the logic binds them to the state after
    the call. *)

Definition copies (x : string) (X : list string) (σ : store) : env :=
  flat_map (fun y => match assoc y σ with Some w => [(copy_name x y, w)] | None => [] end) X.

Lemma append_inj_r : forall p s t, (p ++ s = p ++ t)%string -> s = t.
Proof. induction p as [|c p IH]; intros s t H; cbn in H; [exact H | injection H as H; exact (IH s t H)]. Qed.

Lemma copy_name_inj_r : forall r y1 y2, copy_name r y1 = copy_name r y2 -> y1 = y2.
Proof.
  intros r y1 y2 H. unfold copy_name, dotted in H. apply append_inj_r in H. cbn in H. now injection H.
Qed.

Lemma assoc_copies_memb : forall x X σ y,
  assoc (copy_name x y) (copies x X σ) = if memb y X then assoc y σ else None.
Proof.
  intros x X σ y. induction X as [|y0 X IH]; [reflexivity | ].
  cbn [copies flat_map]. fold (copies x X σ). rewrite assoc_app, IH.
  change (memb y (y0 :: X)) with (String.eqb y y0 || memb y X).
  destruct (String.eqb_spec y y0) as [-> | Hne]; cbn [orb].
  - destruct (assoc y0 σ) as [w | ] eqn:E0; [now rewrite assoc_cons_eq | ].
    cbn [assoc]. destruct (memb y0 X); reflexivity.
  - destruct (assoc y0 σ) as [w | ]; [ | reflexivity].
    rewrite assoc_cons_neq by (intros Ec; apply Hne, (copy_name_inj_r x y y0 Ec)). reflexivity.
Qed.

Lemma assoc_copies : forall x X σ y, In y X -> assoc (copy_name x y) (copies x X σ) = assoc y σ.
Proof. intros x X σ y H. rewrite assoc_copies_memb, (proj2 (memb_In y X) H). reflexivity. Qed.

Lemma assoc_copies_key : forall x X σ z, assoc z (copies x X σ) <> None ->
  exists y, In y X /\ z = copy_name x y.
Proof.
  intros x X σ z. induction X as [|y0 X IH]; intros H; [contradiction | ].
  cbn [copies flat_map] in H. fold (copies x X σ) in H. rewrite assoc_app in H.
  destruct (assoc y0 σ) as [w | ].
  - destruct (String.eqb_spec z (copy_name x y0)) as [-> | Hne].
    + exists y0. split; [now left | reflexivity].
    + rewrite assoc_cons_neq in H by exact Hne. destruct (IH H) as (y & Hy & ->).
      exists y. split; [now right | reflexivity].
  - destruct (IH H) as (y & Hy & ->). exists y. split; [now right | reflexivity].
Qed.

(** ** The environment of a body on entry *)

Lemma args_bound : forall ps vs G gvs z, vals_typed ps vs -> vals_typed G gvs -> In z (map fst (ps ++ G)) ->
  exists w, assoc z (bind_vals ps vs ++ bind_vals G gvs) = Some w.
Proof.
  intros ps vs G gvs z Hvs Hgvs Hz. rewrite map_app in Hz. rewrite assoc_app.
  apply in_app_or in Hz as [Hz | Hz].
  - destruct (assoc_In_some _ _ Hz) as (U & E). destruct (assoc_bind_vals ps vs z U Hvs E) as (w & -> & _). eauto.
  - destruct (assoc z (bind_vals ps vs)) as [w | ]; [eauto | ].
    destruct (assoc_In_some _ _ Hz) as (U & E). destruct (assoc_bind_vals G gvs z U Hgvs E) as (w & -> & _). eauto.
Qed.

(** A state variable is no parameter and no ghost parameter, and
    neither is its [old.y]. *)
Lemma delta_outside : forall Δ ps G y, delta_ok Δ = true -> params_ok Δ ps = true -> ghosts_ok Δ G = true ->
  assoc y Δ <> None ->
  assoc y ps = None /\ assoc y G = None /\ assoc (old_name y) ps = None /\ assoc (old_name y) G = None.
Proof.
  intros Δ ps G y HΔ Hps HG Hy. repeat split.
  - destruct (assoc y ps) as [T | ] eqn:Ez; [exfalso | reflexivity].
    destruct (param_xi Δ ps y T Hps Ez) as ((_ & Hd & _) & _). contradiction.
  - destruct (assoc y G) as [T | ] eqn:Ez; [exfalso | reflexivity].
    destruct (ghost_xi Δ G y T HΔ HG Ez) as ((_ & Hd & _) & _). contradiction.
  - destruct (assoc (old_name y) ps) as [T | ] eqn:Ez; [exfalso | reflexivity].
    destruct (param_xi Δ ps _ T Hps Ez) as ((_ & _ & Ho) & _). exact (Ho y Hy eq_refl).
  - destruct (assoc (old_name y) G) as [T | ] eqn:Ez; [exfalso | reflexivity].
    destruct (ghost_xi Δ G _ T HΔ HG Ez) as ((_ & _ & Ho) & _). exact (Ho y Hy eq_refl).
Qed.

Lemma bind_vals_key : forall ps vs z, assoc z (bind_vals ps vs) <> None -> assoc z ps <> None.
Proof. intros ps vs z H E. apply H, assoc_bind_vals_none, E. Qed.

Lemma state_env_key : forall Δ σ z, assoc z (state_env Δ σ) <> None -> assoc z Δ <> None.
Proof.
  intros Δ σ z H. rewrite assoc_state_env in H. destruct (has z Δ) eqn:Eh; [ | contradiction].
  exact (has_assoc _ _ Eh).
Qed.

Lemma assoc_state_env_in : forall Δ σ y, assoc y Δ <> None -> assoc y (state_env Δ σ) = assoc y σ.
Proof.
  intros Δ σ y H. rewrite assoc_state_env. destruct (has y Δ) eqn:Eh; [reflexivity | ].
  apply has_false in Eh. contradiction.
Qed.
