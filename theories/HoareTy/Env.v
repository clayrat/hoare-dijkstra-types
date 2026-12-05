(** * Programs and the logic

    Stage 2: the contracts of the primitives agree with their semantics
    ([prim_spec_sound]), as in lecture 9: on arguments of the declared
    types that satisfy the precondition, in the valuation of the
    environment of the parameters, the primitive is not stuck, and its
    result has its type and satisfies the postcondition.  New are [set]
    and [pop]: the precondition of [set] excludes [SBounds], that of
    [pop] excludes [SEmpty], and the lengths are those of the
    postconditions.

    Stage 4 adds here the valuation of an environment and two states,
    the lemma of the current names μ and the freshness of names. *)

From Stdlib Require Import String List Bool ZArith Lia.
Import ListNotations.
From Liquid.Common Require Import Result.
From Liquid.Logic Require Import Formula.
From Liquid.Lang Require Import Typing(nu).
From Liquid.Lang Require Import Eval(bind_params).
From Liquid.Refine Require Import Env(hold).
From Liquid.Refine Require Import Spec(contract(..), c_pre, c_post).
From Hoare.Lang Require Import Syntax Store Typing Eval.
From Hoare.HoareTy Require Import Spec.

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
