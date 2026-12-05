(** * The index of a body

    [windex Γ μ e ψ] is the walk of [gen] as one nested formula of the
    type [wpf] of lecture 9: a conjunction splits, [p ⇒ w] carries a
    hypothesis, [∀r. w] binds the name of a result, and a leaf is a goal
    with its label.

      windex(return a)         = ψ[a/ν, μ(x)/x, x/old.x]
      windex(let r = op(ā); e) = Pre_op(ā) ∧ ∀r. Post_op(ā, r) ⇒ windex(e)
      windex(let r = read y; e) = ∀r. r = μ(y) ⇒ windex(e)
      windex(write y a; e)     = windex(e) with μ[y ↦ a]
      windex(let r = f(ā; ḡ); e)
                               = P(…) ∧ ∀r ∀r.y₁ … ∀r.yₙ. Q(…) ⇒ windex(e) with μ′
      windex(if c …)           = (c ⇒ windex(e₁)) ∧ (¬c ⇒ windex(e₂))

    The index of the body is computed, not written: [ret] is the
    [return] of indices (the goal at the current names), [let] is their
    [bind] (the index of the rest under the hypothesis of the first
    step), and a call is the index w_{P,Q} of its Hoare type: its
    precondition and, for every result and final state, its
    postcondition.  A [write] is the substitution [ψ[a/y]], delayed in μ
    until a goal is reached.

    [gen_flatten]: [gen] is [flatten] of this index, by [flatten] of
    lecture 9.  That the formula denotes the composition of [wret],
    [wbind] and [wOf] of the model is an open obligation of level 3. *)

From Stdlib Require Import String List Bool ZArith.
Import ListNotations.
From Liquid.Logic Require Import Formula Subst Obligation.
From Liquid.Lang Require Import Typing(tenv).
From Liquid.Refine Require Import Spec(contract(..), c_pre, c_post, pre_inst, post_inst, atom_type,
  cond_formula, extend).
From Liquid.Refine Require Import Wp(wpf(..), emit, flatten).
From Hoare.Lang Require Import Names Syntax Typing.
From Hoare.Logic Require Import Wpf.
From Hoare.HoareTy Require Import Spec Gen.

Local Open Scope list_scope.

Section Index.
  Variable P : prog.
  Variable Sp : hspec.
  Variable Δ : senv.
  Variable scope : string.

  Fixpoint windex (Γ : tenv) (μ : cur) (e : expr) (ψ : formula) : wpf :=
    match e with
    | ERet a => WGoal (LResult scope) (ret_goal Δ μ (atom_type Γ a) a ψ)
    | EPrim x p args e' =>
        let c := prim_contract p in
        let T := snd (prim_sig p) in
        WAnd (WGoal (LPre scope (prim_name p) x) (pre_inst c (prim_params p) args))
             (WAll x (WImp (post_inst c (prim_params p) T args x) (windex ((x, T) :: Γ) μ e' ψ)))
    | ECall x f args gs e' =>
        match find_fun f P with
        | Some fd =>
            let c := hcontract_of Sp f in
            let μ' := cur_call μ x (hc_mod c) in
            WAnd (WGoal (LPre scope f x) (call_pre Δ μ c (fd_params fd) args gs))
                 (WAll x (walls (map (copy_name x) (hc_mod c))
                    (WImp (call_post Δ μ μ' c (fd_params fd) (fd_ret fd) args gs x)
                          (windex ((x, fd_ret fd) :: Γ) μ' e' ψ))))
        | None => WGoal (LPre scope f x) ffalse
        end
    | ERead x y e' =>
        let T := state_type Δ y in
        WAll x (WImp (read_hyp T x (cur_get μ y)) (windex ((x, T) :: Γ) μ e' ψ))
    | EWrite y a e' => windex Γ (cur_set μ y a) e' ψ
    | EIf c e1 e2 =>
        WAnd (WImp (cond_formula c) (windex Γ μ e1 ψ)) (WImp (FNot (cond_formula c)) (windex Γ μ e2 ψ))
    end.

  Theorem gen_flatten : forall Γ μ φ e ψ, gen P Sp Δ scope Γ μ φ e ψ = flatten φ (windex Γ μ e ψ).
  Proof.
    intros Γ μ φ e. revert Γ μ φ.
    induction e as [a | x p args e IH | x f args gs e IH | x y e IH | y a e IH | c e1 IH1 e2 IH2];
      intros Γ μ φ ψ; cbn.
    - reflexivity.
    - now rewrite IH.
    - destruct (find_fun f P); [ | reflexivity]. cbn. rewrite flatten_walls. cbn. now rewrite IH.
    - apply IH.
    - apply IH.
    - now rewrite IH1, IH2.
  Qed.
End Index.
