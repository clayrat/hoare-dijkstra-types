(** * Hoare contracts and their meaning

    A contract {P} x:A {Q} of a procedure has four fields (plan, stage 0):

    - [hc_ghost]: the ghost parameters [gh.y] with their types; nonempty
      only for the procedures of loops, filled by the translation
      (decision 9);
    - [hc_pre]: conjuncts over the parameters, the ghost parameters and
      the state on entry;
    - [hc_post]: a formula over the parameters, the ghost parameters, the
      result ν, the state on exit ([x]) and on entry ([old.x]);
    - [hc_mod]: the state variables the procedure may change.

    A client is an expression under a precondition against a
    postcondition, both over the state.

    The meaning of a contract is given here, before any algorithm, so
    that the guarantees of Contracts.v are stated over it: a formula
    holds in the valuation of an environment ([hold] of lecture 9), and
    the environment of a pre- or postcondition binds the parameters to
    the arguments, the ghost parameters to their values, the state
    variables to the state, and, in a postcondition, ν to the result and
    [old.x] to the value of [x] on entry.  The names of a scoped formula
    are disjoint (stage 0), but a state is admissible with keys outside
    Δ, [old.x] among them, and a lookup takes the first binding: so the
    state comes last, after every name it could hide — in a
    postcondition after the copies [old.x] of the state on entry.  The
    names before it are plain parameters outside Δ, ghost parameters
    [gh.y], ν and [old.y]; a variable of Δ, plain, is then found in the
    state, where the evaluator reads it.

    Stage 2 adds:

    - the contract of a procedure without an entry in the table
      ([hcontract_of]): no ghost parameters, precondition and
      postcondition [true], [modifies {}];
    - the contracts of the primitives, in the format of lecture 9: a
      refinement of every parameter and one of the result.  [set(a, i, v)]
      asks [0 ≤ i ∧ i < len a] and gives [len ν = len a]; [pop(a)] asks
      [0 < len a] and gives [len ν = len a − 1]; the others are those of
      lecture 9, and the postcondition of [get] is still [true];
    - the scopes and sorts of the contracts ([spec_ok]): the
      precondition over the parameters, the ghost parameters and Δ, the
      postcondition over these, ν, and [old.x] for every [x] of Δ;
      [modifies] lists variables of Δ; every entry of the table names a
      function of the program, once.  The proofs read the check of the
      table through [spec_ok_parts] and the check of one contract
      through [hcontract_ok_parts];
    - the syntactic check of [modifies] ([mods_ok]): a body writes only
      the variables of its [modifies] and calls only procedures whose
      [modifies] is included in it.  It gives no obligations. *)

From Stdlib Require Import String List ZArith.
Import ListNotations.
From Liquid.Common Require Import Assoc.
From Liquid.Logic Require Import Formula.
From Liquid.Lang Require Import Typing(nu, distinct, distinct_NoDup).
From Liquid.Lang Require Import Eval(bind_params).
From Liquid.Refine Require Import Env(hold, scoped).
From Liquid.Refine Require Import Spec(contract(..), scope_of).
From Hoare.Lang Require Import Names Syntax Store.

Local Open Scope string_scope.
Local Open Scope list_scope.

Record hcontract : Type := mkHC {
  hc_ghost : list (string * ty);
  hc_pre : list formula;
  hc_post : formula;
  hc_mod : list string
}.

Definition hspec : Type := list (string * hcontract).

Record client : Type := mkClient {
  cl_pre : list formula;
  cl_body : expr;
  cl_post : formula
}.

(** ** The environments of a contract *)

Definition bind_vals (ps : list (string * ty)) (vs : list value) : env :=
  combine (map fst ps) vs.

Definition old_env (σ : store) : env := map (fun p => (old_name (fst p), snd p)) σ.

Definition pre_env (ps : list (string * ty)) (vs : list value)
  (G : list (string * ty)) (gvs : list value) (σ : store) : env :=
  bind_vals ps vs ++ bind_vals G gvs ++ σ.

Definition post_env (ps : list (string * ty)) (vs : list value)
  (G : list (string * ty)) (gvs : list value) (v : value) (σ σ' : store) : env :=
  (nu, v) :: bind_vals ps vs ++ bind_vals G gvs ++ old_env σ ++ σ'.

Definition pre_holds (c : hcontract) (ps : list (string * ty)) (vs gvs : list value)
  (σ : store) : Prop :=
  Forall (hold (pre_env ps vs (hc_ghost c) gvs σ)) (hc_pre c).

Definition post_holds (c : hcontract) (ps : list (string * ty)) (vs gvs : list value)
  (v : value) (σ σ' : store) : Prop :=
  hold (post_env ps vs (hc_ghost c) gvs v σ σ') (hc_post c).

(** Values of the declared types, one for each parameter. *)
Definition vals_typed (ps : list (string * ty)) (vs : list value) : Prop :=
  Forall2 (fun p v => has_ty v (snd p) = true) ps vs.

(** ** Lookups in the environments of a contract *)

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

Lemma assoc_bind_vals_none : forall ps vs y, assoc y ps = None -> assoc y (bind_vals ps vs) = None.
Proof.
  induction ps as [|[x T] ps IH]; intros [|v vs] y H; cbn in *; try reflexivity.
  destruct (String.eqb y x); [discriminate H | apply IH, H].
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

(** ** The contract of a procedure *)

Definition default_hc : hcontract := mkHC [] [] ftrue [].

Definition hcontract_of (Sp : hspec) (f : string) : hcontract :=
  match assoc f Sp with Some c => c | None => default_hc end.

(** ** The contracts of the primitives *)

Definition prim_params (p : prim) : list (string * ty) :=
  match p with
  | PAdd | PSub => [("x", TyInt); ("y", TyInt)]
  | PLength | PPop => [("a", TyArr)]
  | PGet => [("a", TyArr); ("i", TyInt)]
  | PSet => [("a", TyArr); ("i", TyInt); ("v", TyInt)]
  end.

Definition in_bounds_f : formula := FAnd (FLe (TConst 0) (TVar "i")) (FLt (TVar "i") (TLen "a")).

Definition prim_contract (p : prim) : contract :=
  match p with
  | PAdd => mkContract [ftrue; ftrue] (FEq (TVar nu) (TAdd (TVar "x") (TVar "y")))
  | PSub => mkContract [ftrue; ftrue] (FEq (TVar nu) (TSub (TVar "x") (TVar "y")))
  | PLength => mkContract [ftrue] (FAnd (FEq (TVar nu) (TLen "a")) (FLe (TConst 0) (TVar nu)))
  | PGet => mkContract [ftrue; in_bounds_f] ftrue
  | PSet => mkContract [ftrue; in_bounds_f; ftrue] (FEq (TLen nu) (TLen "a"))
  | PPop => mkContract [FLt (TConst 0) (TLen "a")] (FEq (TLen nu) (TSub (TLen "a") (TConst 1)))
  end.

(** ** Scopes and sorts *)

(** The names [old.x] with the types of the state variables. *)
Definition old_ctx (Δ : senv) : list (string * ty) := map (fun p => (old_name (fst p), snd p)) Δ.

Definition pre_ctx (ps G : list (string * ty)) (Δ : senv) : list (string * ty) := ps ++ G ++ Δ.

Definition post_ctx (ps G : list (string * ty)) (T : ty) (Δ : senv) : list (string * ty) :=
  (nu, T) :: ps ++ G ++ Δ ++ old_ctx Δ.

Definition hcontract_ok (Δ : senv) (ps : list (string * ty)) (T : ty) (c : hcontract) : bool :=
  forallb (formula_ok [] (scope_of (pre_ctx ps (hc_ghost c) Δ))) (hc_pre c)
  && formula_ok [] (scope_of (post_ctx ps (hc_ghost c) T Δ)) (hc_post c)
  && forallb (fun y => has y Δ) (hc_mod c).

(** What a proof reads of the check: the parts of a contract in scope.
    The guarantee of algorithm 2 (HoareTy/Sound.v) and the agreement of
    the two algorithms (Vc/AgreeAll.v) both read the check through this
    lemma; neither unfolds [hcontract_ok]. *)
Lemma hcontract_ok_parts : forall Δ ps T c, hcontract_ok Δ ps T c = true ->
  Forall (scoped (ps ++ hc_ghost c ++ Δ)) (hc_pre c) /\
  scoped ((nu, T) :: ps ++ hc_ghost c ++ Δ ++ old_ctx Δ) (hc_post c) /\
  (forall y, In y (hc_mod c) -> assoc y Δ <> None).
Proof.
  intros Δ ps T c H. unfold hcontract_ok in H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  rewrite forallb_forall in H1, H3. split; [ | split].
  - apply Forall_forall. intros q Hq. exact (H1 q Hq).
  - exact H2.
  - intros y Hy. exact (has_assoc _ _ (H3 y Hy)).
Qed.

Definition spec_ok (Δ : senv) (Sp : hspec) (P : prog) : bool :=
  distinct (map fst Sp)
  && forallb (fun en => match find_fun (fst en) P with Some _ => true | None => false end) Sp
  && forallb (fun fd => hcontract_ok Δ (fd_params fd) (fd_ret fd) (hcontract_of Sp (fd_name fd))) P.

(** What a proof reads of the check of the table: the names of its
    entries are distinct, every entry names a function of the program,
    and the contract of every function passes [hcontract_ok].
    HoareTy/Sound.v and Vc/AgreeAll.v both read the check through this
    lemma; neither unfolds [spec_ok]. *)
Lemma spec_ok_parts : forall Δ Sp P, spec_ok Δ Sp P = true ->
  NoDup (map fst Sp) /\
  (forall f c, In (f, c) Sp -> exists fd, find_fun f P = Some fd) /\
  (forall fd, In fd P -> hcontract_ok Δ (fd_params fd) (fd_ret fd) (hcontract_of Sp (fd_name fd)) = true).
Proof.
  intros Δ Sp P H. unfold spec_ok in H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  rewrite forallb_forall in H2, H3. split; [exact (distinct_NoDup _ H1) | split].
  - intros f c Hin. pose proof (H2 (f, c) Hin) as E. cbn [fst] in E.
    destruct (find_fun f P) as [fd | ]; [exists fd; reflexivity | discriminate E].
  - exact H3.
Qed.

(** ** [modifies] *)

(** The writes of [e], and the [modifies] of the procedures it calls,
    are within [X]: [subset] of lecture 9. *)
Fixpoint writes_within (Sp : hspec) (X : list string) (e : expr) : bool :=
  match e with
  | ERet _ => true
  | EPrim _ _ _ e' | ERead _ _ e' => writes_within Sp X e'
  | ECall _ f _ _ e' => subset (hc_mod (hcontract_of Sp f)) X && writes_within Sp X e'
  | EWrite y _ e' => subset [y] X && writes_within Sp X e'
  | EIf _ e1 e2 => writes_within Sp X e1 && writes_within Sp X e2
  end.

Definition mods_ok (Sp : hspec) (P : prog) : bool :=
  forallb (fun fd => writes_within Sp (hc_mod (hcontract_of Sp (fd_name fd))) (fd_body fd)) P.
