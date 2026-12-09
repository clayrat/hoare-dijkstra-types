(** * The generator of algorithm 2

    [gen Γ μ φ e ψ] walks the body forward, as [gen] of lecture 9: it
    accumulates the hypotheses [φ] and emits the flat obligations.  New
    is the map μ of the current names: to every state variable it gives
    the atom of the logic that holds its value now.  On entry μ(x) = x,
    the name of the value on entry; [write y a] replaces μ(y) by [a], an
    atom, so a write needs no fresh name.  The ghost names and [old.x]
    are not in μ.  An empty μ is the identity.

      return a:              emit φ ⇒ ψ[a/ν, μ(x)/x, x/old.x]
      let r = op(ā) in e:    emit φ ⇒ Pre_op(ā), go on under φ ∧ Post_op(ā, r)
      let r = read y in e:   go on under φ ∧ r = μ(y)       (y an integer)
                                       φ ∧ len r = len μ(y)  (y an array)
      write y a; e:          go on with μ[y ↦ a]
      let r = f(ā; ḡ) in e:  emit φ ⇒ P[ā/params, ḡ/ghosts, μ(x)/x];
                             go on with μ′ = μ[y ↦ r.y for y in X]
                             under φ ∧ Q[r/ν, ā, ḡ, μ′(x)/x, μ(x)/old.x]
      if c then e₁ else e₂:  gen(φ ∧ c, e₁, ψ) and gen(φ ∧ ¬c, e₂, ψ)

    Here (G, P, Q, X) is the contract of [f]: ghost parameters,
    precondition, postcondition and [modifies].  The term of a ghost
    argument is [x] for [old.x] of the caller, its value on entry, and
    [gh.y] itself for a ghost parameter of the caller.  A variable
    outside X keeps its current name across the call: [modifies X] is
    the hypothesis [y′ = y] for [y ∉ X], built into μ′ (plan, section 3
    of the lecture).  Every substitution is simultaneous (Logic/Subst.v),
    and the namespaces are disjoint (stage 0): parameters and [let] names
    are plain or numbered, state variables plain and distinct from them,
    copies [r.y], [old.x] and [gh.y] of their own forms.

    Primitives and branches are those of lecture 9 with the table of
    Spec.v.  An obligation whose goal is syntactically [true] is not
    emitted ([emit] of lecture 9).  HoareTy/Index.v builds the same
    walk as a nested formula and proves that [gen] unfolds it. *)

From Stdlib Require Import String List.
Import ListNotations.
From Liquid.Common Require Import Assoc.
From Liquid.Logic Require Import Formula Subst Obligation.
From Liquid.Lang Require Import Typing(tenv, nu).
From Liquid.Refine Require Import Spec(aterm, bind_atom, inst_subst, res_subst, pre_inst, post_inst,
  atom_type, cond_formula, extend).
From Liquid.Refine Require Import Wp(emit).
From Hoare.Lang Require Import Names Syntax Store Typing.
From Hoare.HoareTy Require Import Spec.

Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** Current names *)

Definition cur : Type := list (string * atom).

Definition cur_get (μ : cur) (y : string) : atom :=
  match assoc y μ with Some a => a | None => AVar y end.

Definition cur_set (μ : cur) (y : string) (a : atom) : cur := (y, a) :: μ.

(** After [let r = f(…)]: the copies [r.y] for the variables of [X]. *)
Definition cur_call (μ : cur) (r : string) (X : list string) : cur :=
  map (fun y => (y, AVar (copy_name r y))) X ++ μ.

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

(** ** Instances of the contracts *)

(** The state variables [y] of Δ, renamed by [name], sent to [img y]. *)
Fixpoint bind_state (Δ : senv) (name : string -> string) (img : string -> atom) (s : subst) : subst :=
  match Δ with
  | [] => s
  | (y, T) :: Δ' => bind_atom (name y) T (img y) (bind_state Δ' name img s)
  end.

(** The term of a ghost argument in the caller: [old.y] is [y], the
    caller's own name for its entry value; [gh.y] is itself. *)
Definition ghost_atom (g : garg) : atom :=
  match g with GOld y => AVar y | GGh y => AVar (gh_name y) end.

Fixpoint bind_ghosts (G : list (string * ty)) (gs : list garg) (s : subst) : subst :=
  match G, gs with
  | (g, T) :: G', ga :: gs' => bind_atom g T (ghost_atom ga) (bind_ghosts G' gs' s)
  | _, _ => s
  end.

(** The goal at [return a]: [ψ[a/ν, μ(x)/x, x/old.x]]. *)
Definition ret_goal (Δ : senv) (μ : cur) (T : ty) (a : atom) (ψ : formula) : formula :=
  fsubst (bind_atom nu T a (bind_state Δ (fun y => y) (cur_get μ)
            (bind_state Δ old_name (fun y => AVar y) subst_empty))) ψ.

(** The hypothesis of [let r = read y], [a] the current name of [y]. *)
Definition read_hyp (T : ty) (r : string) (a : atom) : formula :=
  match T, a with
  | TyInt, _ => FEq (TVar r) (aterm a)
  | TyArr, AVar z => FEq (TLen r) (TLen z)
  | _, _ => ftrue
  end.

(** The parameters and the ghost parameters of a callee by the arguments. *)
Definition call_args (ps : list (string * ty)) (args : list atom) (G : list (string * ty))
  (gs : list garg) : subst :=
  bind_ghosts G gs (inst_subst ps args).

Definition call_pre (Δ : senv) (μ : cur) (c : hcontract) (ps : list (string * ty)) (args : list atom)
  (gs : list garg) : formula :=
  fconj (map (fsubst (bind_state Δ (fun y => y) (cur_get μ) (call_args ps args (hc_ghost c) gs))) (hc_pre c)).

(** [μ] before the call, [μ'] after it. *)
Definition call_post (Δ : senv) (μ μ' : cur) (c : hcontract) (ps : list (string * ty)) (T : ty)
  (args : list atom) (gs : list garg) (r : string) : formula :=
  fsubst (res_subst T r (bind_state Δ (fun y => y) (cur_get μ')
            (bind_state Δ old_name (cur_get μ) (call_args ps args (hc_ghost c) gs)))) (hc_post c).

(** ** The generator *)

Section Gen.
  Variable P : prog.
  Variable Sp : hspec.
  Variable Δ : senv.
  Variable scope : string.

  Fixpoint gen (Γ : tenv) (μ : cur) (φ : list formula) (e : expr) (ψ : formula) : list obligation :=
    match e with
    | ERet a => emit (LResult scope) φ (ret_goal Δ μ (atom_type Γ a) a ψ)
    | EPrim x p args e' =>
        let c := prim_contract p in
        let T := snd (prim_sig p) in
        emit (LPre scope (prim_name p) x) φ (pre_inst c (prim_params p) args)
          ++ gen ((x, T) :: Γ) μ (extend φ (post_inst c (prim_params p) T args x)) e' ψ
    | ECall x f args gs e' =>
        match find_fun f P with
        | Some fd =>
            let c := hcontract_of Sp f in
            let μ' := cur_call μ x (hc_mod c) in
            emit (LPre scope f x) φ (call_pre Δ μ c (fd_params fd) args gs)
              ++ gen ((x, fd_ret fd) :: Γ) μ'
                     (extend φ (call_post Δ μ μ' c (fd_params fd) (fd_ret fd) args gs x)) e' ψ
        | None => emit (LPre scope f x) φ ffalse
        end
    | ERead x y e' =>
        let T := state_type Δ y in
        gen ((x, T) :: Γ) μ (extend φ (read_hyp T x (cur_get μ y))) e' ψ
    | EWrite y a e' => gen Γ (cur_set μ y a) φ e' ψ
    | EIf c e1 e2 =>
        gen Γ μ (extend φ (cond_formula c)) e1 ψ ++ gen Γ μ (extend φ (FNot (cond_formula c))) e2 ψ
    end.
End Gen.
