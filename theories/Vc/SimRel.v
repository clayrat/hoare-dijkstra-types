(** * The simulation relation

    The relation between the formulas of the two algorithms, with what
    it rests on: the map [view] between their valuations, the invariant
    [Inv], and the general rules of [sim].  The inductions on terms and
    commands that establish it along the translation are in Vc/Sim.v.

    ** The two valuations

    Algorithm 2 names every value: a [let] binds [tmp.N], and the map μ
    of current names says which name holds a state variable now.
    Algorithm 1 has no such names: it substitutes terms into its
    continuation, and a variable [x] of its formula is the current value
    of [x].  [view μ ρ] turns a valuation ρ of algorithm 2 into the one
    of algorithm 1:

    - a state variable [x] is the value in ρ of its current name μ(x);
      for an array, the length;
    - [old.x] is the value on entry: of [x] itself in the body of a
      procedure, where μ starts as the identity, of the ghost parameter
      [gh.x] in the body of a loop; the main command has no [old]
      ([oimg]);
    - the names algorithm 1 binds too — the results [rd.N] of reads, the
      copies [cl.N.y] of calls and loops — are as in ρ;
    - the names of algorithm 2 alone, [tmp.N] and [gh.y], are taken from
      a fixed valuation β, so [view] does not depend on them.

    ** The relation

    Θ is a set of valuations of algorithm 2: those with non-negative
    array lengths that satisfy the hypotheses gathered on the path.
    [sim Θ μ w₂ w₁] says: w₂ holds in every ρ of Θ exactly when w₁
    holds in [view μ ρ] for every ρ of Θ.  The two sides are quantified
    apart ([vall], [aall]), and [sim] is the equivalence of the two
    statements, not of w₂ at ρ and w₁ at [view μ ρ] for each ρ.  Where
    algorithm 1 substitutes a term t, algorithm 2 has a hypothesis
    [tmp.n = t]; at a ρ that falsifies it the implication holds
    whatever w₁ is.  For [x := 1 + 2] against [x = 0] the index has a
    node [WAll "tmp.0"] over the implication
    [tmp.0 = 1 + 2 ⇒ tmp.0 = 0].  At a fixed ρ [wsem] passes the node
    [WAll] and checks the implication at the value ρ gives [tmp.0]: it
    is true at the zero valuation and false where [tmp.0] is 3.  [wp]
    is the goal [1 + 2 = 0], false everywhere.

    Nor is it an equivalence of the goals one by one: after [pop]
    algorithm 2 knows [len tmp′ = len tmp − 1] only where the goal
    [0 < len a] holds, and that goal is another conjunct.

    [Inv n μ Θ] keeps what the steps need: the lengths are non-negative;
    Θ does not constrain [tmp.j] for j ≥ n, the temporaries not bound
    yet, and no current name is one of them; an array has a name.  A
    [let tmp.n = …] of the translation adds a hypothesis that defines
    [tmp.n]; since [view] does not see [tmp.n] and Θ did not constrain
    it, the side of algorithm 1 loses nothing ([aall_restrict]).

    Besides the rules of [sim], the module has the steps of algorithm 1
    as changes of the view ([view_assign], [view_assign_arr],
    [view_copies], [view_pop], [view_set]), the current names of the
    state variables ([arrs], [inv_start], [view_back]), and the
    formulas of the program under the layers of [gen] ([state_layer],
    [two_layer], [loop_layer]). *)

From Stdlib Require Import String List ZArith Lia.
Import ListNotations.
From Liquid.Common Require Import Assoc.
From Liquid.Logic Require Import Formula Subst Obligation.
From Liquid.Lang Require Import Typing(nu).
From Liquid.Refine Require Import Env(fnames, scoped, scoped_fv, names_of_iff, names_len_iff).
From Liquid.Refine Require Import Spec(aterm, abatom, bind_atom).
From Liquid.Refine Require Import Wp(wpf(..)).
From Liquid.Solver Require Import Diff(node(..)).
From Hoare.Logic Require Import Wpf Wsem.
From Hoare.Lang Require Import Names Syntax Typing.
From Hoare.HoareTy Require Import Spec Gen Chain Env.
From Hoare.While Require Import Translate.
From Hoare.Vc Require Import Wp SimCond.

Local Open Scope Z_scope.
Local Open Scope list_scope.

(** ** Atoms in a valuation *)

Definition aint (ρ : valuation) (a : atom) : Z := teval ρ (aterm a).

Definition alen (ρ : valuation) (a : atom) : Z := match a with AVar w => vlen ρ w | _ => 0 end.

Lemma alen_nonneg : forall ρ a, lens_nonneg ρ -> 0 <= alen ρ a.
Proof. intros ρ a H. destruct a; cbn; first [apply H | lia]. Qed.

(** ** The layers of a substitution

    Every substitution of [gen] is built of layers [bind_state]: the
    names [name y] of the variables of a context to the atoms [img y].
    In the valuation of the substitution a name of the layer has the
    value of its atom, another name the value the rest gives it. *)

Lemma layer_int : forall (D : senv) name img s ρ y,
  (forall y1 y2, name y1 = name y2 -> y1 = y2) -> assoc y D = Some TyInt ->
  vint (subst_val (bind_state D name img s) ρ) (name y) = aint ρ (img y).
Proof.
  intros D name img s ρ y Hinj E. rewrite bind_state_all. cbn [subst_val vint].
  rewrite (bind_all_int _ s (name y) (img y)); [reflexivity | ]. now rewrite assoc_stL, E.
Qed.

Lemma layer_arr : forall (D : senv) name img s ρ y w,
  (forall y1 y2, name y1 = name y2 -> y1 = y2) -> assoc y D = Some TyArr -> img y = AVar w ->
  vlen (subst_val (bind_state D name img s) ρ) (name y) = vlen ρ w.
Proof.
  intros D name img s ρ y w Hinj E Ew. rewrite bind_state_all. cbn [subst_val vlen].
  rewrite (bind_all_arr _ s (name y) TyArr w); [reflexivity | now rewrite assoc_stL, E, Ew | reflexivity].
Qed.

Lemma layer_miss : forall (D : senv) name img s ρ z,
  (forall y, has y D = true -> z <> name y) ->
  vint (subst_val (bind_state D name img s) ρ) z = vint (subst_val s ρ) z /\
  vlen (subst_val (bind_state D name img s) ρ) z = vlen (subst_val s ρ) z.
Proof.
  intros D name img s ρ z H. rewrite bind_state_all.
  destruct (bind_all_miss (stL D name img) s z (assoc_stL_none D name img z H)) as (A & _ & C).
  cbn [subst_val vint vlen]. rewrite A, C. split; reflexivity.
Qed.

(** The identity is injective. *)
Lemma id_inj : forall y1 y2 : string, (fun y => y) y1 = (fun y => y) y2 -> y1 = y2.
Proof. intros y1 y2 H. exact H. Qed.

(** The identity layer. *)
Lemma bind_id_veq : forall (D : senv) ρ,
  veq (subst_val (bind_state D (fun y => y) (fun y => AVar y) subst_empty) ρ) ρ.
Proof.
  induction D as [|[y T] D IH]; intros ρ; [repeat split | ].
  destruct (IH ρ) as (A & B & C). cbn [bind_state].
  destruct T; cbn [bind_atom aterm abatom]; (split; [ | split]); intros x;
    cbn [subst_val vint vbool vlen add_int add_bool add_arr s_int s_bool s_arr assoc]; unfold arr_image;
    cbn [add_int add_bool add_arr s_int s_bool s_arr assoc];
    try (destruct (String.eqb x y) eqn:E; [apply String.eqb_eq in E; subst x; reflexivity | ]);
    first [exact (A x) | exact (B x) | exact (C x)].
Qed.

(** ** The substitutions of a call in algorithm 1 *)

Lemma copy_int_in : forall (D : senv) r X x, assoc x D = Some TyInt -> In x X ->
  assoc x (s_int (copy_subst D r X)) = Some (TVar (copy_name r x)).
Proof.
  induction D as [|[y T] D IH]; intros r X x E Hx; cbn [assoc] in E; [discriminate E | ].
  cbn [copy_subst]. destruct (String.eqb x y) eqn:Exy.
  - apply String.eqb_eq in Exy. subst y. injection E as ->. rewrite (proj2 (memb_In x X) Hx).
    cbn [rename add_int s_int assoc]. now rewrite String.eqb_refl.
  - destruct (memb y X); [ | exact (IH r X x E Hx)].
    destruct T; cbn [rename add_int add_arr s_int assoc]; rewrite ?Exy; exact (IH r X x E Hx).
Qed.

Lemma copy_int_none : forall (D : senv) r X x, (forall T, In (x, T) D -> T = TyArr \/ ~ In x X) ->
  assoc x (s_int (copy_subst D r X)) = None.
Proof.
  induction D as [|[y T] D IH]; intros r X x H; [reflexivity | ].
  assert (IH' : assoc x (s_int (copy_subst D r X)) = None).
  { apply IH. intros T' HT. apply H. now right. }
  cbn [copy_subst]. destruct (memb y X) eqn:Ey; [ | exact IH'].
  destruct (String.eqb x y) eqn:Exy.
  - apply String.eqb_eq in Exy. subst y.
    destruct (H T (or_introl eq_refl)) as [-> | Hn]; [exact IH' | ]. exfalso. apply Hn, memb_In, Ey.
  - destruct T; cbn [rename add_int add_arr s_int assoc]; rewrite ?Exy; exact IH'.
Qed.

Lemma copy_arr_in : forall (D : senv) r X x, assoc x D = Some TyArr -> In x X ->
  assoc x (s_arr (copy_subst D r X)) = Some (copy_name r x).
Proof.
  induction D as [|[y T] D IH]; intros r X x E Hx; cbn [assoc] in E; [discriminate E | ].
  cbn [copy_subst]. destruct (String.eqb x y) eqn:Exy.
  - apply String.eqb_eq in Exy. subst y. injection E as ->. rewrite (proj2 (memb_In x X) Hx).
    cbn [rename add_arr s_arr assoc]. now rewrite String.eqb_refl.
  - destruct (memb y X); [ | exact (IH r X x E Hx)].
    destruct T; cbn [rename add_int add_arr s_arr assoc]; rewrite ?Exy; exact (IH r X x E Hx).
Qed.

Lemma copy_arr_none : forall (D : senv) r X x, (forall T, In (x, T) D -> T <> TyArr \/ ~ In x X) ->
  assoc x (s_arr (copy_subst D r X)) = None.
Proof.
  induction D as [|[y T] D IH]; intros r X x H; [reflexivity | ].
  assert (IH' : assoc x (s_arr (copy_subst D r X)) = None).
  { apply IH. intros T' HT. apply H. now right. }
  cbn [copy_subst]. destruct (memb y X) eqn:Ey; [ | exact IH'].
  destruct (String.eqb x y) eqn:Exy.
  - apply String.eqb_eq in Exy. subst y.
    destruct (H T (or_introl eq_refl)) as [Hn | Hn]; [ | exfalso; apply Hn, memb_In, Ey].
    destruct T; try contradiction; exact IH'.
  - destruct T; cbn [rename add_int add_arr s_arr assoc]; rewrite ?Exy; exact IH'.
Qed.

(** Outside the names [old.y], [call_subst] is [copy_subst]. *)
Lemma call_subst_plain : forall (D : senv) r X x, (forall y, x <> old_name y) ->
  assoc x (s_int (call_subst D r X)) = assoc x (s_int (copy_subst D r X)) /\
  assoc x (s_arr (call_subst D r X)) = assoc x (s_arr (copy_subst D r X)).
Proof.
  induction D as [|[y T] D IH]; intros r X x Hx; [split; reflexivity | ].
  destruct (IH r X x Hx) as [A B]. pose proof (proj2 (String.eqb_neq x (old_name y)) (Hx y)) as Ho.
  cbn [call_subst copy_subst].
  destruct (memb y X); destruct T; cbn [rename add_int add_arr s_int s_arr assoc]; rewrite ?Ho;
    try (destruct (String.eqb x y)); auto.
Qed.

Lemma call_old_int : forall (D : senv) r X y, assoc y D = Some TyInt ->
  (forall z U, In (z, U) D -> z <> old_name y) ->
  assoc (old_name y) (s_int (call_subst D r X)) = Some (TVar y).
Proof.
  induction D as [|[z U] D IH]; intros r X y E H; cbn [assoc] in E; [discriminate E | ].
  pose proof (H z U (or_introl eq_refl)) as Hz.
  pose proof (proj2 (String.eqb_neq (old_name y) z) (fun e => Hz (eq_sym e))) as Hf.
  cbn [call_subst]. destruct (String.eqb y z) eqn:Eyz.
  - apply String.eqb_eq in Eyz. subst z. injection E as ->.
    destruct (memb y X); cbn [rename add_int s_int assoc]; rewrite ?Hf, String.eqb_refl; reflexivity.
  - assert (Ho : String.eqb (old_name y) (old_name z) = false).
    { apply String.eqb_neq. intros e. apply old_name_inj in e. subst z. rewrite String.eqb_refl in Eyz.
      discriminate Eyz. }
    assert (IH' : assoc (old_name y) (s_int (call_subst D r X)) = Some (TVar y)).
    { apply IH; [exact E | ]. intros z' U' Hin. apply (H z' U'). now right. }
    destruct (memb z X); destruct U; cbn [rename add_int add_arr s_int assoc]; rewrite ?Hf, ?Ho; exact IH'.
Qed.

Lemma call_old_arr : forall (D : senv) r X y, assoc y D = Some TyArr ->
  (forall z U, In (z, U) D -> z <> old_name y) ->
  assoc (old_name y) (s_arr (call_subst D r X)) = Some y.
Proof.
  induction D as [|[z U] D IH]; intros r X y E H; cbn [assoc] in E; [discriminate E | ].
  pose proof (H z U (or_introl eq_refl)) as Hz.
  pose proof (proj2 (String.eqb_neq (old_name y) z) (fun e => Hz (eq_sym e))) as Hf.
  cbn [call_subst]. destruct (String.eqb y z) eqn:Eyz.
  - apply String.eqb_eq in Eyz. subst z. injection E as ->.
    destruct (memb y X); cbn [rename add_arr s_arr assoc]; rewrite ?Hf, String.eqb_refl; reflexivity.
  - assert (Ho : String.eqb (old_name y) (old_name z) = false).
    { apply String.eqb_neq. intros e. apply old_name_inj in e. subst z. rewrite String.eqb_refl in Eyz.
      discriminate Eyz. }
    assert (IH' : assoc (old_name y) (s_arr (call_subst D r X)) = Some y).
    { apply IH; [exact E | ]. intros z' U' Hin. apply (H z' U'). now right. }
    destruct (memb z X); destruct U; cbn [rename add_int add_arr s_arr assoc]; rewrite ?Hf, ?Ho; exact IH'.
Qed.

(** ** The ghost parameters as layers *)

(** The term of the ghost argument for [gh.y]: [y] for [old.y], in a
    procedure; [gh.y] itself in the body of a loop. *)
Definition gimg (b : bool) (y : string) : atom :=
  ghost_atom (if b then gh_name y else old_name y).

Lemma bind_ghosts_state : forall (gv : senv) b s,
  bind_ghosts (ghost_params gv) (ghost_args b gv) s = bind_state gv gh_name (gimg b) s.
Proof.
  induction gv as [|[y T] gv IH]; intros b s; [reflexivity | ].
  cbn [ghost_params ghost_args map bind_ghosts bind_state fst snd]. f_equal. apply IH.
Qed.

Lemma old_to_gh_state : forall (gv : senv), (forall y U, In (y, U) gv -> U = TyInt \/ U = TyArr) ->
  old_to_gh gv = bind_state gv old_name (fun y => AVar (gh_name y)) subst_empty.
Proof.
  induction gv as [|[y T] gv IH]; intros H; [reflexivity | ].
  unfold old_to_gh in *. cbn [fold_right bind_state fst snd].
  rewrite IH by (intros y' U' Hin; apply (H y' U'); now right).
  destruct (H y T (or_introl eq_refl)) as [-> | ->]; reflexivity.
Qed.

Lemma ghost_args_self : forall (gv : senv), map fst (ghost_params gv) = ghost_args true gv.
Proof. intros gv. unfold ghost_params, ghost_args. rewrite map_map. reflexivity. Qed.

Lemma subst_empty_int : forall ρ x, vint (subst_val subst_empty ρ) x = vint ρ x.
Proof. reflexivity. Qed.

Lemma subst_empty_len : forall ρ x, vlen (subst_val subst_empty ρ) x = vlen ρ x.
Proof. reflexivity. Qed.

(** ** The temporaries not bound yet

    [low n x]: [x] is no [tmp.j] with j ≥ n.  Two valuations are equal
    below [n] when they differ only at such temporaries. *)

Definition low (n : nat) (x : string) : Prop := forall j, (n <= j)%nat -> x <> tmp_name j.

Definition atom_low (n : nat) (a : atom) : Prop := match a with AVar x => low n x | _ => True end.

Definition eq_below (n : nat) (ρ ρ' : valuation) : Prop :=
  (forall x, low n x -> vint ρ x = vint ρ' x) /\ (forall x, vbool ρ x = vbool ρ' x) /\
  (forall x, low n x -> vlen ρ x = vlen ρ' x).

Lemma low_mono : forall n n' x, (n <= n')%nat -> low n x -> low n' x.
Proof. intros n n' x H L j Hj. apply L. lia. Qed.

Lemma atom_low_mono : forall n n' a, (n <= n')%nat -> atom_low n a -> atom_low n' a.
Proof. intros n n' a H L. destruct a; cbn in *; auto. exact (low_mono n n' _ H L). Qed.

Lemma low_tmp : forall n j, (j < n)%nat -> low n (tmp_name j).
Proof. intros n j H i Hi E. apply tmp_name_inj in E. lia. Qed.

Lemma low_class : forall n x, (forall j, classify x <> KTmp j) -> low n x.
Proof. intros n x H j _ E. apply (H j). rewrite E. apply classify_tmp. Qed.

Lemma low_plain : forall n x, plain x = true -> low n x.
Proof. intros n x H. apply low_class. intros j. rewrite (classify_plain x H). discriminate. Qed.

Lemma eq_below_mono : forall n n' ρ ρ', (n <= n')%nat -> eq_below n' ρ ρ' -> eq_below n ρ ρ'.
Proof.
  intros n n' ρ ρ' H (A & B & C).
  split; [ | split]; [intros x L; apply A, (low_mono n n' x H L) | exact B | intros x L; apply C, (low_mono n n' x H L)].
Qed.

Lemma aint_below : forall n a ρ ρ', atom_low n a -> eq_below n ρ ρ' -> aint ρ a = aint ρ' a.
Proof. intros n a ρ ρ' L (A & _ & _). destruct a; cbn in *; auto. Qed.

Lemma alen_below : forall n a ρ ρ', atom_low n a -> eq_below n ρ ρ' -> alen ρ a = alen ρ' a.
Proof. intros n a ρ ρ' L (_ & _ & C). destruct a; cbn in *; auto. Qed.

Lemma eq_below_int : forall n j ρ z, (n <= j)%nat -> eq_below n ρ (vset_int ρ (tmp_name j) z).
Proof.
  intros n j ρ z H. split; [ | split]; [intros x L | intros x; reflexivity | intros x _; reflexivity].
  unfold vset_int. cbn [vint].
  destruct (String.eqb_spec x (tmp_name j)) as [E | _]; [exfalso; exact (L j H E) | reflexivity].
Qed.

Lemma eq_below_len : forall n j ρ z, (n <= j)%nat -> eq_below n ρ (vset_len ρ (tmp_name j) z).
Proof.
  intros n j ρ z H. split; [ | split]; [intros x _; reflexivity | intros x; reflexivity | intros x L].
  unfold vset_len. cbn [vlen].
  destruct (String.eqb_spec x (tmp_name j)) as [E | _]; [exfalso; exact (L j H E) | reflexivity].
Qed.

(** ** The value of [old.y]

    The main command has no [old]; in the body of a procedure [old.y] is
    the value of [y] on entry, the name [y] of the generator; in the
    body of a loop it is the ghost parameter [gh.y]. *)

Definition oimg (m : vmode) (y : string) : option atom :=
  match m with VMain => None | VProc => Some (AVar y) | VLoop => Some (AVar (gh_name y)) end.

(** ** The state variables *)

Section Delta.
  Variable Δ : senv.
  Hypothesis HΔ : delta_ok Δ = true.

  Local Notation delta_assoc := (delta_assoc Δ HΔ).
  Local Notation delta_ty := (delta_ty Δ HΔ).

  Lemma delta_var : forall y U, assoc y Δ = Some U -> plain y = true /\ var_name y = true.
  Proof.
    intros y U H. destruct (delta_plain Δ y HΔ) as (A & B & _); [congruence | auto].
  Qed.

  Lemma delta_dotted : forall x, plain x = false -> assoc x Δ = None.
  Proof.
    intros x Hx. destruct (assoc x Δ) as [U | ] eqn:E; [ | reflexivity].
    destruct (delta_var x U E) as [Hp _]. congruence.
  Qed.

  Lemma delta_has : forall y, has y Δ = true -> plain y = true.
  Proof.
    intros y H. unfold has in H. destruct (assoc y Δ) as [U | ] eqn:E; [ | discriminate H].
    exact (proj1 (delta_var y U E)).
  Qed.

  (** The scope of a postcondition. *)
  Lemma post_ctx_cases : forall x U, In (x, U) ((nu, TyUnit) :: Δ ++ old_ctx Δ) ->
    U = TyUnit \/ assoc x Δ = Some U \/ exists y, x = old_name y /\ assoc y Δ = Some U.
  Proof.
    intros x U [E | H]; [injection E as _ <-; now left | right].
    apply in_app_or in H as [H | H]; [left; exact (delta_assoc x U H) | right].
    unfold old_ctx in H. apply in_map_iff in H as ([y T] & E & Hy). cbn [fst snd] in E.
    injection E as <- <-. exists y. split; [reflexivity | exact (delta_assoc y T Hy)].
  Qed.

  (** A formula over the state under the layer of the current names. *)
  Lemma state_layer : forall ki ρ ρ' img s0 p, scoped Δ p ->
    (forall y, assoc y Δ = Some TyInt -> vint ρ' y = aint ρ (img y)) ->
    (forall y, assoc y Δ = Some TyArr -> exists w, img y = AVar w /\ vlen ρ' y = vlen ρ w) ->
    holds ki ρ (fsubst (bind_state Δ (fun y => y) img s0) p) <-> holds ki ρ' p.
  Proof.
    intros ki ρ ρ' img s0 p Hp Hi Ha. rewrite holds_subst. apply holds_agree.
    destruct (scoped_fv Δ p Hp) as (A & B & C).
    split; [ | split]; intros y Hy.
    - apply A, names_of_iff, delta_assoc in Hy.
      pose proof (layer_int Δ (fun y => y) img s0 ρ y id_inj Hy) as E. cbn beta in E.
      rewrite E. symmetry. exact (Hi y Hy).
    - apply B, names_of_iff, delta_assoc in Hy. destruct (delta_ty y TyBool Hy); discriminate.
    - apply C, names_len_iff in Hy as (U & Hy & HU). apply delta_assoc in Hy.
      destruct (delta_ty y U Hy) as [-> | ->]; [discriminate HU | ].
      destruct (Ha y Hy) as (w & Ew & Hw).
      pose proof (layer_arr Δ (fun y => y) img s0 ρ y w id_inj Hy Ew) as E. cbn beta in E.
      rewrite E. symmetry. exact Hw.
  Qed.

  Lemma old_not_delta : forall y z, has z Δ = true -> old_name y <> z.
  Proof. intros y z Hz E. apply delta_has in Hz. rewrite <- E, old_not_plain in Hz. discriminate Hz. Qed.

  Lemma gh_not_delta : forall y z, has z Δ = true -> gh_name y <> z.
  Proof. intros y z Hz E. apply delta_has in Hz. rewrite <- E, gh_not_plain in Hz. discriminate Hz. Qed.

  (** A postcondition under the layers of the state after and before. *)
  Lemma two_layer : forall ki ρ ρ' img1 img2 q,
    scoped ((nu, TyUnit) :: Δ ++ old_ctx Δ) q ->
    (forall y, assoc y Δ = Some TyInt ->
       vint ρ' y = aint ρ (img1 y) /\ vint ρ' (old_name y) = aint ρ (img2 y)) ->
    (forall y, assoc y Δ = Some TyArr -> exists w1 w2, img1 y = AVar w1 /\ img2 y = AVar w2 /\
       vlen ρ' y = vlen ρ w1 /\ vlen ρ' (old_name y) = vlen ρ w2) ->
    holds ki ρ (fsubst (bind_state Δ (fun y => y) img1 (bind_state Δ old_name img2 subst_empty)) q)
    <-> holds ki ρ' q.
  Proof.
    intros ki ρ ρ' img1 img2 q Hq Hi Ha. rewrite holds_subst. apply holds_agree.
    destruct (scoped_fv _ q Hq) as (A & B & C).
    set (s2 := bind_state Δ old_name img2 subst_empty).
    assert (Hold : forall y, vint (subst_val (bind_state Δ (fun y => y) img1 s2) ρ) (old_name y)
                             = vint (subst_val s2 ρ) (old_name y) /\
                             vlen (subst_val (bind_state Δ (fun y => y) img1 s2) ρ) (old_name y)
                             = vlen (subst_val s2 ρ) (old_name y)).
    { intros y. apply layer_miss. intros z Hz. exact (old_not_delta y z Hz). }
    split; [ | split]; intros x Hx.
    - apply A, names_of_iff, post_ctx_cases in Hx. destruct Hx as [Hx | [Hx | (y & -> & Hy)]]; [discriminate Hx | | ].
      + pose proof (layer_int Δ (fun y => y) img1 s2 ρ x id_inj Hx) as E. cbn beta in E.
        rewrite E. symmetry. apply Hi, Hx.
      + rewrite (proj1 (Hold y)). unfold s2. rewrite (layer_int Δ old_name img2 subst_empty ρ y old_name_inj Hy).
        symmetry. apply Hi, Hy.
    - apply B, names_of_iff, post_ctx_cases in Hx. destruct Hx as [Hx | [Hx | (y & -> & Hy)]]; [discriminate Hx | | ].
      + destruct (delta_ty x TyBool Hx); discriminate.
      + destruct (delta_ty y TyBool Hy); discriminate.
    - apply C, names_len_iff in Hx as (U & Hx & HU). apply post_ctx_cases in Hx.
      destruct Hx as [-> | [Hx | (y & -> & Hy)]]; [discriminate HU | | ].
      + destruct (delta_ty x U Hx) as [-> | ->]; [discriminate HU | ].
        destruct (Ha x Hx) as (w1 & w2 & E1 & E2 & H1 & H2).
        pose proof (layer_arr Δ (fun y => y) img1 s2 ρ x w1 id_inj Hx E1) as E. cbn beta in E.
        rewrite E. symmetry. exact H1.
      + destruct (delta_ty y U Hy) as [-> | ->]; [discriminate HU | ].
        destruct (Ha y Hy) as (w1 & w2 & E1 & E2 & H1 & H2).
        rewrite (proj2 (Hold y)). unfold s2.
        rewrite (layer_arr Δ old_name img2 subst_empty ρ y w2 old_name_inj Hy E2). symmetry. exact H2.
  Qed.

  (** An invariant of a loop with ghost variables [gv], under the
      renaming [old.y ↦ gh.y] of its contract and then the layer of the
      current names: [old.y] is what the rest [s0] of the substitution
      gives to [gh.y]. *)
  Lemma loop_layer : forall ki ctx (gv : senv) ρ ρ' img s0 p,
    scoped ctx p ->
    (forall y U, In (y, U) gv -> U = TyInt \/ U = TyArr) ->
    (forall x U, In (x, U) ctx -> In x (fnames p) -> assoc x Δ = Some U \/
       exists y, x = old_name y /\ assoc y gv = Some U /\
         match U with
         | TyInt => vint ρ' x = vint (subst_val s0 ρ) (gh_name y)
         | _ => vlen ρ' x = vlen (subst_val s0 ρ) (gh_name y)
         end) ->
    (forall y, assoc y Δ = Some TyInt -> vint ρ' y = aint ρ (img y)) ->
    (forall y, assoc y Δ = Some TyArr -> exists w, img y = AVar w /\ vlen ρ' y = vlen ρ w) ->
    holds ki ρ (fsubst (bind_state Δ (fun y => y) img s0) (fsubst (old_to_gh gv) p)) <-> holds ki ρ' p.
  Proof.
    intros ki ctx gv ρ ρ' img s0 p Hp Hgv Hctx Hi Ha. rewrite !holds_subst. apply holds_agree.
    destruct (scoped_fv ctx p Hp) as (A & B & C). rewrite (old_to_gh_state gv Hgv).
    set (σ := bind_state Δ (fun y => y) img s0).
    assert (Hpl : forall x U, assoc x Δ = Some U -> forall y, has y gv = true -> x <> old_name y).
    { intros x U Hx y _ E. destruct (delta_var x U Hx) as [Hpx _]. rewrite E, old_not_plain in Hpx.
      discriminate Hpx. }
    assert (Hgh : forall y, vint (subst_val σ ρ) (gh_name y) = vint (subst_val s0 ρ) (gh_name y) /\
                            vlen (subst_val σ ρ) (gh_name y) = vlen (subst_val s0 ρ) (gh_name y)).
    { intros y. apply layer_miss. intros z Hz. exact (gh_not_delta y z Hz). }
    split; [ | split]; intros x Hx.
    - assert (Hn : In x (fnames p)) by (unfold fnames; apply in_or_app; now left).
      apply A, names_of_iff in Hx. apply Hctx in Hx; [ | exact Hn]. destruct Hx as [Hx | (y & -> & Hy & Hv)].
      + rewrite (proj1 (layer_miss gv old_name _ subst_empty (subst_val σ ρ) x (Hpl x TyInt Hx))), subst_empty_int.
        pose proof (layer_int Δ (fun y => y) img s0 ρ x id_inj Hx) as E. cbn beta in E.
        unfold σ. rewrite E. symmetry. apply Hi, Hx.
      + rewrite (layer_int gv old_name _ subst_empty (subst_val σ ρ) y old_name_inj Hy).
        unfold aint. cbn [aterm teval]. rewrite (proj1 (Hgh y)). symmetry. exact Hv.
    - assert (Hn : In x (fnames p)) by (unfold fnames; apply in_or_app; right; apply in_or_app; now left).
      apply B, names_of_iff in Hx. apply Hctx in Hx; [ | exact Hn]. destruct Hx as [Hx | (y & -> & Hy & Hv)].
      + destruct (delta_ty x TyBool Hx); discriminate.
      + apply assoc_some_In in Hy. destruct (Hgv y TyBool Hy); discriminate.
    - assert (Hn : In x (fnames p)) by (unfold fnames; apply in_or_app; right; apply in_or_app; now right).
      apply C, names_len_iff in Hx as (U & Hx & HU). apply Hctx in Hx; [ | exact Hn].
      destruct Hx as [Hx | (y & -> & Hy & Hv)].
      + destruct (delta_ty x U Hx) as [-> | ->]; [discriminate HU | ].
        rewrite (proj2 (layer_miss gv old_name _ subst_empty (subst_val σ ρ) x (Hpl x TyArr Hx))), subst_empty_len.
        destruct (Ha x Hx) as (w & Ew & Hw).
        pose proof (layer_arr Δ (fun y => y) img s0 ρ x w id_inj Hx Ew) as E. cbn beta in E.
        unfold σ. rewrite E. symmetry. exact Hw.
      + destruct (Hgv y U (assoc_some_In y gv U Hy)) as [-> | ->]; [discriminate HU | ].
        rewrite (layer_arr gv old_name _ subst_empty (subst_val σ ρ) y (gh_name y) old_name_inj Hy eq_refl).
        rewrite (proj2 (Hgh y)). symmetry. exact Hv.
  Qed.
End Delta.

Lemma copy_subst_bool : forall D r X, s_bool (copy_subst D r X) = [].
Proof.
  induction D as [|[y T] D IH]; intros r X; cbn [copy_subst]; [reflexivity | ].
  destruct (memb y X); [ | apply IH]. destruct T; cbn [rename add_int add_arr s_bool]; apply IH.
Qed.

(** ** The view, the invariant and the relation *)

Section Rel.
  Variable ki : kinterp.
  (** The values of the names of algorithm 2 alone. *)
  Variable β : valuation.
  Hypothesis Hβ : lens_nonneg β.
  Variable Δ : senv.
  Hypothesis HΔ : delta_ok Δ = true.
  Variable m : vmode.

  Definition view (μ : cur) (ρ : valuation) : valuation :=
    mkVal
      (fun x =>
         match assoc x Δ with
         | Some TyInt => aint ρ (cur_get μ x)
         | Some _ => vint ρ x
         | None =>
             match classify x with
             | KTmp _ | KGh _ => vint β x
             | KOld y =>
                 match assoc y Δ, oimg m y with
                 | Some TyInt, Some a => if String.eqb x (old_name y) then aint ρ a else vint β x
                 | _, _ => vint β x
                 end
             | _ => vint ρ x
             end
         end)
      (vbool ρ)
      (fun x =>
         match assoc x Δ with
         | Some TyArr => alen ρ (cur_get μ x)
         | Some _ => vlen ρ x
         | None =>
             match classify x with
             | KTmp _ | KGh _ => vlen β x
             | KOld y =>
                 match assoc y Δ, oimg m y with
                 | Some TyArr, Some a => if String.eqb x (old_name y) then alen ρ a else vlen β x
                 | _, _ => vlen β x
                 end
             | _ => vlen ρ x
             end
         end).

  Lemma view_int : forall μ ρ y, assoc y Δ = Some TyInt -> vint (view μ ρ) y = aint ρ (cur_get μ y).
  Proof. intros μ ρ y E. unfold view. cbn [vint]. now rewrite E. Qed.

  Lemma view_arr : forall μ ρ y, assoc y Δ = Some TyArr -> vlen (view μ ρ) y = alen ρ (cur_get μ y).
  Proof. intros μ ρ y E. unfold view. cbn [vlen]. now rewrite E. Qed.

  Lemma view_old_int : forall μ ρ y a, assoc y Δ = Some TyInt -> oimg m y = Some a ->
    vint (view μ ρ) (old_name y) = aint ρ a.
  Proof.
    intros μ ρ y a E Ea. unfold view. cbn [vint].
    rewrite (delta_dotted Δ HΔ _ (old_not_plain y)), (classify_old y (proj2 (delta_var Δ HΔ y _ E))), E, Ea.
    now rewrite String.eqb_refl.
  Qed.

  Lemma view_old_arr : forall μ ρ y a, assoc y Δ = Some TyArr -> oimg m y = Some a ->
    vlen (view μ ρ) (old_name y) = alen ρ a.
  Proof.
    intros μ ρ y a E Ea. unfold view. cbn [vlen].
    rewrite (delta_dotted Δ HΔ _ (old_not_plain y)), (classify_old y (proj2 (delta_var Δ HΔ y _ E))), E, Ea.
    now rewrite String.eqb_refl.
  Qed.

  Lemma view_other : forall μ ρ x, assoc x Δ = None ->
    match classify x with KTmp _ | KGh _ | KOld _ => False | _ => True end ->
    vint (view μ ρ) x = vint ρ x /\ vlen (view μ ρ) x = vlen ρ x.
  Proof.
    intros μ ρ x E H. unfold view. cbn [vint vlen]. rewrite E.
    destruct (classify x); try contradiction; split; reflexivity.
  Qed.

  Lemma view_copy : forall μ ρ r y U, copy_base r = true -> assoc y Δ = Some U ->
    vint (view μ ρ) (copy_name r y) = vint ρ (copy_name r y) /\
    vlen (view μ ρ) (copy_name r y) = vlen ρ (copy_name r y).
  Proof.
    intros μ ρ r y U Hr Hy. apply view_other; [apply (delta_dotted Δ HΔ), plain_dotted | ].
    rewrite (classify_copy r y Hr (proj2 (delta_var Δ HΔ y U Hy))). exact I.
  Qed.

  Lemma view_rd : forall μ ρ N, vint (view μ ρ) (rd_name N) = vint ρ (rd_name N).
  Proof.
    intros μ ρ N. apply view_other; [apply (delta_dotted Δ HΔ), plain_dotted | ].
    rewrite classify_rd. exact I.
  Qed.

  Lemma view_nonneg : forall μ ρ, lens_nonneg ρ -> lens_nonneg (view μ ρ).
  Proof.
    intros μ ρ H x. unfold view. cbn [vlen].
    repeat match goal with |- context [match ?e with _ => _ end] => destruct e end;
      first [apply H | apply Hβ | apply alen_nonneg, H].
  Qed.

  (** [view] reads μ only at the variables of Δ. *)
  Lemma view_mu_int : forall μ μ' ρ z, (assoc z Δ = Some TyInt -> cur_get μ z = cur_get μ' z) ->
    vint (view μ ρ) z = vint (view μ' ρ) z.
  Proof.
    intros μ μ' ρ z H. unfold view. cbn [vint].
    destruct (assoc z Δ) as [[] | ]; try reflexivity. now rewrite H.
  Qed.

  Lemma view_mu_len : forall μ μ' ρ z, (assoc z Δ = Some TyArr -> cur_get μ z = cur_get μ' z) ->
    vlen (view μ ρ) z = vlen (view μ' ρ) z.
  Proof.
    intros μ μ' ρ z H. unfold view. cbn [vlen].
    destruct (assoc z Δ) as [[] | ]; try reflexivity. now rewrite H.
  Qed.

  Lemma oimg_low : forall n y U a, assoc y Δ = Some U -> oimg m y = Some a -> atom_low n a.
  Proof.
    intros n y U a Hy Ha. destruct (delta_var Δ HΔ y U Hy) as [Hp Hv].
    unfold oimg in Ha. destruct m; [discriminate Ha | injection Ha as <- | injection Ha as <-]; cbn [atom_low].
    - apply low_plain, Hp.
    - apply low_class. intros j. rewrite (classify_gh y Hv). discriminate.
  Qed.

  (** [view] does not see the temporaries not bound yet. *)
  Lemma view_below : forall n μ ρ ρ', (forall y U, assoc y Δ = Some U -> atom_low n (cur_get μ y)) ->
    eq_below n ρ ρ' -> veq (view μ ρ) (view μ ρ').
  Proof.
    intros n μ ρ ρ' Hlow E. pose proof E as (A & B & C).
    split; [ | split]; intros x; unfold view; cbn [vint vbool vlen]; [ | apply B | ].
    - destruct (assoc x Δ) as [U | ] eqn:Ex.
      + assert (Hx : low n x) by (apply low_plain; exact (proj1 (delta_var Δ HΔ x U Ex))).
        destruct U; try apply A, Hx. exact (aint_below n _ ρ ρ' (Hlow x TyInt Ex) E).
      + destruct (classify x) as [ | N | N | N | N | r0 y0 | y | y | ] eqn:Ec; try reflexivity;
          try (apply A, low_class; intros j; rewrite Ec; discriminate).
        destruct (assoc y Δ) as [[] | ] eqn:Ey; try reflexivity.
        destruct (oimg m y) as [a | ] eqn:Ea; [ | reflexivity].
        destruct (String.eqb x (old_name y)); [ | reflexivity].
        exact (aint_below n a ρ ρ' (oimg_low n y TyInt a Ey Ea) E).
    - destruct (assoc x Δ) as [U | ] eqn:Ex.
      + assert (Hx : low n x) by (apply low_plain; exact (proj1 (delta_var Δ HΔ x U Ex))).
        destruct U; try apply C, Hx. exact (alen_below n _ ρ ρ' (Hlow x TyArr Ex) E).
      + destruct (classify x) as [ | N | N | N | N | r0 y0 | y | y | ] eqn:Ec; try reflexivity;
          try (apply C, low_class; intros j; rewrite Ec; discriminate).
        destruct (assoc y Δ) as [[] | ] eqn:Ey; try reflexivity.
        destruct (oimg m y) as [a | ] eqn:Ea; [ | reflexivity].
        destruct (String.eqb x (old_name y)); [ | reflexivity].
        exact (alen_below n a ρ ρ' (oimg_low n y TyArr a Ey Ea) E).
  Qed.

  (** *** The steps of algorithm 1 as changes of the view *)

  Lemma view_assign : forall μ ρ x u a, assoc x Δ = Some TyInt -> teval (view μ ρ) u = aint ρ a ->
    veq (subst_val (add_int x u subst_empty) (view μ ρ)) (view (cur_set μ x a) ρ).
  Proof.
    intros μ ρ x u a Hx Hu. split; [ | split]; intros z.
    - cbn [subst_val add_int s_int subst_empty vint assoc].
      destruct (String.eqb z x) eqn:Ezx; cbv iota.
      + apply String.eqb_eq in Ezx. subst z. rewrite Hu, (view_int _ ρ x Hx), cur_get_set_eq. reflexivity.
      + apply String.eqb_neq in Ezx. apply view_mu_int. intros _. symmetry. apply cur_get_set_neq, Ezx.
    - reflexivity.
    - change (vlen (view μ ρ) z = vlen (view (cur_set μ x a) ρ) z).
      apply view_mu_len. intros Hz. symmetry. apply cur_get_set_neq. intros ->. congruence.
  Qed.

  Lemma view_assign_arr : forall μ ρ x b w t, assoc x Δ = Some TyArr -> assoc b Δ = Some TyArr ->
    cur_get μ b = AVar w -> vlen ρ t = vlen ρ w ->
    veq (subst_val (add_arr x b subst_empty) (view μ ρ)) (view (cur_set μ x (AVar t)) ρ).
  Proof.
    intros μ ρ x b w t Hx Hb Ew Ht. split; [ | split]; intros z.
    - change (vint (view μ ρ) z = vint (view (cur_set μ x (AVar t)) ρ) z).
      apply view_mu_int. intros Hz. symmetry. apply cur_get_set_neq. intros ->. congruence.
    - reflexivity.
    - cbn [subst_val vlen]. unfold arr_image. cbn [add_arr s_arr subst_empty assoc].
      destruct (String.eqb z x) eqn:Ezx; cbv iota.
      + apply String.eqb_eq in Ezx. subst z.
        rewrite (view_arr μ ρ b Hb), Ew, (view_arr _ ρ x Hx), cur_get_set_eq. cbn [alen]. symmetry. exact Ht.
      + apply String.eqb_neq in Ezx. apply view_mu_len. intros _. symmetry. apply cur_get_set_neq, Ezx.
  Qed.

  Lemma view_copies : forall μ ρ r X, copy_base r = true ->
    veq (subst_val (copy_subst Δ r X) (view μ ρ)) (view (cur_call μ r X) ρ).
  Proof.
    intros μ ρ r X Hr. split; [ | split]; intros z.
    - cbn [subst_val vint]. destruct (in_dec string_dec z X) as [Hin | Hout].
      + destruct (assoc z Δ) as [U | ] eqn:Ez.
        * destruct (delta_ty Δ HΔ z U Ez) as [-> | ->].
          -- rewrite (copy_int_in Δ r X z Ez Hin). cbn [teval].
             rewrite (proj1 (view_copy μ ρ r z TyInt Hr Ez)), (view_int _ ρ z Ez), (cur_get_call_in μ r X z Hin).
             reflexivity.
          -- rewrite copy_int_none; [apply view_mu_int; congruence | ].
             intros T HT. left. apply (delta_assoc Δ HΔ) in HT. congruence.
        * rewrite copy_int_none; [apply view_mu_int; congruence | ].
          intros T HT. apply (delta_assoc Δ HΔ) in HT. congruence.
      + rewrite copy_int_none; [ | intros T _; right; exact Hout].
        apply view_mu_int. intros _. symmetry. apply cur_get_call_out, Hout.
    - cbn [subst_val vbool]. rewrite copy_subst_bool. reflexivity.
    - cbn [subst_val vlen]. unfold arr_image. destruct (in_dec string_dec z X) as [Hin | Hout].
      + destruct (assoc z Δ) as [U | ] eqn:Ez.
        * destruct (delta_ty Δ HΔ z U Ez) as [-> | ->].
          -- rewrite copy_arr_none; [apply view_mu_len; congruence | ].
             intros T HT. left. apply (delta_assoc Δ HΔ) in HT. congruence.
          -- rewrite (copy_arr_in Δ r X z Ez Hin).
             rewrite (proj2 (view_copy μ ρ r z TyArr Hr Ez)), (view_arr _ ρ z Ez), (cur_get_call_in μ r X z Hin).
             reflexivity.
        * rewrite copy_arr_none; [apply view_mu_len; congruence | ].
          intros T HT. apply (delta_assoc Δ HΔ) in HT. congruence.
      + rewrite copy_arr_none; [ | intros T _; right; exact Hout].
        apply view_mu_len. intros _. symmetry. apply cur_get_call_out, Hout.
  Qed.

  Lemma view_pop : forall μ ρ a t, assoc a Δ = Some TyArr -> vlen ρ t = alen ρ (cur_get μ a) - 1 ->
    veq (vset_len (view μ ρ) a (teval (view μ ρ) (TSub (TLen a) (TConst 1))))
        (view (cur_set μ a (AVar t)) ρ).
  Proof.
    intros μ ρ a t Ha Ht. split; [ | split]; intros z.
    - change (vint (view μ ρ) z = vint (view (cur_set μ a (AVar t)) ρ) z).
      apply view_mu_int. intros Hz. symmetry. apply cur_get_set_neq. intros ->. congruence.
    - reflexivity.
    - unfold vset_len. cbn [vlen teval]. destruct (String.eqb z a) eqn:Eza.
      + apply String.eqb_eq in Eza. subst z.
        rewrite (view_arr μ ρ a Ha), (view_arr _ ρ a Ha), cur_get_set_eq. cbn [alen]. symmetry. exact Ht.
      + apply String.eqb_neq in Eza. apply view_mu_len. intros _. symmetry. apply cur_get_set_neq, Eza.
  Qed.

  Lemma view_set : forall μ ρ a t, assoc a Δ = Some TyArr -> vlen ρ t = alen ρ (cur_get μ a) ->
    veq (view μ ρ) (view (cur_set μ a (AVar t)) ρ).
  Proof.
    intros μ ρ a t Ha Ht. split; [ | split]; intros z.
    - apply view_mu_int. intros Hz. symmetry. apply cur_get_set_neq. intros ->. congruence.
    - reflexivity.
    - destruct (String.eqb z a) eqn:Eza.
      + apply String.eqb_eq in Eza. subst z.
        rewrite (view_arr μ ρ a Ha), (view_arr _ ρ a Ha), cur_get_set_eq. cbn [alen]. symmetry. exact Ht.
      + apply String.eqb_neq in Eza. apply view_mu_len. intros _. symmetry. apply cur_get_set_neq, Eza.
  Qed.

  (** The postcondition of a callee: the instance of algorithm 2 under ρ
      is the instance of algorithm 1 under the view. *)
  Lemma call_post_view : forall μ ρ r X q,
    (forall y, assoc y Δ = Some TyArr -> exists w, cur_get μ y = AVar w) ->
    copy_base r = true -> scoped ((nu, TyUnit) :: Δ ++ old_ctx Δ) q ->
    holds ki ρ (fsubst (bind_state Δ (fun y => y) (cur_get (cur_call μ r X))
                          (bind_state Δ old_name (cur_get μ) subst_empty)) q)
    <-> holds ki (view μ ρ) (fsubst (call_subst Δ r X) q).
  Proof.
    intros μ ρ r X q Harr Hr Hq. rewrite (holds_subst ki (call_subst Δ r X)).
    assert (Hpl : forall y U, assoc y Δ = Some U -> forall y', y <> old_name y').
    { intros y U Hy y' E. destruct (delta_var Δ HΔ y U Hy) as [Hp _].
      rewrite E, old_not_plain in Hp. discriminate Hp. }
    assert (Hno : forall y z U, In (z, U) Δ -> z <> old_name y).
    { intros y z U Hz. exact (Hpl z U (delta_assoc Δ HΔ z U Hz) y). }
    apply (two_layer Δ HΔ); [exact Hq | | ].
    - intros y Hy. split.
      + transitivity (vint (subst_val (copy_subst Δ r X) (view μ ρ)) y).
        * cbn [subst_val vint]. now rewrite (proj1 (call_subst_plain Δ r X y (Hpl y TyInt Hy))).
        * rewrite (proj1 (view_copies μ ρ r X Hr) y). apply view_int, Hy.
      + cbn [subst_val vint]. rewrite (call_old_int Δ r X y Hy (Hno y)). cbn [teval]. apply view_int, Hy.
    - intros y Hy. destruct (Harr y Hy) as (w2 & E2).
      assert (E1 : exists w1, cur_get (cur_call μ r X) y = AVar w1).
      { destruct (in_dec string_dec y X) as [Hin | Hout];
          [rewrite (cur_get_call_in μ r X y Hin) | rewrite (cur_get_call_out μ r X y Hout)]; eauto. }
      destruct E1 as (w1 & E1). exists w1, w2. split; [exact E1 | split; [exact E2 | split]].
      + transitivity (vlen (subst_val (copy_subst Δ r X) (view μ ρ)) y).
        * cbn [subst_val vlen]. unfold arr_image.
          now rewrite (proj2 (call_subst_plain Δ r X y (Hpl y TyArr Hy))).
        * rewrite (proj2 (proj2 (view_copies μ ρ r X Hr)) y), (view_arr _ ρ y Hy), E1. reflexivity.
      + cbn [subst_val vlen]. unfold arr_image. rewrite (call_old_arr Δ r X y Hy (Hno y)).
        rewrite (view_arr μ ρ y Hy), E2. reflexivity.
  Qed.

  (** *** The invariant *)

  Record Inv (n : nat) (μ : cur) (Θ : valuation -> Prop) : Prop := mkInv {
    inv_nonneg : forall ρ, Θ ρ -> lens_nonneg ρ;
    inv_closed : forall ρ ρ', Θ ρ -> eq_below n ρ ρ' -> lens_nonneg ρ' -> Θ ρ';
    inv_low : forall y U, assoc y Δ = Some U -> atom_low n (cur_get μ y);
    inv_arr : forall y, assoc y Δ = Some TyArr -> exists w, cur_get μ y = AVar w
  }.

  Lemma inv_and : forall n n' μ Θ (Q : valuation -> Prop),
    Inv n μ Θ -> (n <= n')%nat -> (forall ρ ρ', eq_below n' ρ ρ' -> Q ρ -> Q ρ') ->
    Inv n' μ (fun ρ => Θ ρ /\ Q ρ).
  Proof.
    intros n n' μ Θ Q HI Hn HQ. constructor.
    - intros ρ [H _]. exact (inv_nonneg n μ Θ HI ρ H).
    - intros ρ ρ' [H H'] E Hl. split; [ | exact (HQ ρ ρ' E H')].
      exact (inv_closed n μ Θ HI ρ ρ' H (eq_below_mono n n' ρ ρ' Hn E) Hl).
    - intros y U Hy. exact (atom_low_mono n n' _ Hn (inv_low n μ Θ HI y U Hy)).
    - exact (inv_arr n μ Θ HI).
  Qed.

  Lemma inv_mu : forall n μ μ' Θ, Inv n μ Θ ->
    (forall y U, assoc y Δ = Some U -> atom_low n (cur_get μ' y)) ->
    (forall y, assoc y Δ = Some TyArr -> exists w, cur_get μ' y = AVar w) -> Inv n μ' Θ.
  Proof.
    intros n μ μ' Θ HI Hl Ha. constructor; [exact (inv_nonneg n μ Θ HI) | exact (inv_closed n μ Θ HI) | exact Hl | exact Ha].
  Qed.

  (** A hypothesis of algorithm 1 keeps the invariant. *)
  Lemma inv_view : forall n μ Θ p, Inv n μ Θ -> Inv n μ (fun ρ => Θ ρ /\ holds ki (view μ ρ) p).
  Proof.
    intros n μ Θ p HI. apply (inv_and n n μ Θ _ HI (le_n n)). intros ρ ρ' E Hp.
    exact (proj1 (holds_veq ki _ _ p (view_below n μ ρ ρ' (inv_low n μ Θ HI) E)) Hp).
  Qed.

  (** *** The relation *)

  Definition vall (Θ : valuation -> Prop) (w : wpf) : Prop := forall ρ, Θ ρ -> wsem ki ρ w.

  Definition aall (Θ : valuation -> Prop) (μ : cur) (w : wpf) : Prop :=
    forall ρ, Θ ρ -> wsem ki (view μ ρ) w.

  Definition sim (Θ : valuation -> Prop) (μ : cur) (w2 w1 : wpf) : Prop := vall Θ w2 <-> aall Θ μ w1.

  Lemma vall_imp : forall Θ (Q : valuation -> Prop) h w,
    (forall ρ, Θ ρ -> (holds ki ρ h <-> Q ρ)) ->
    vall Θ (WImp h w) <-> vall (fun ρ => Θ ρ /\ Q ρ) w.
  Proof.
    intros Θ Q h w H. unfold vall. cbn [wsem]. split.
    - intros A ρ [Hρ HQ]. apply A; [exact Hρ | apply H; assumption].
    - intros A ρ Hρ Hh. apply A. split; [exact Hρ | apply H; assumption].
  Qed.

  (** A hypothesis that only defines temporaries not bound yet costs
      algorithm 1 nothing. *)
  Lemma aall_restrict : forall n μ Θ (Q : valuation -> Prop) w,
    Inv n μ Θ ->
    (forall ρ, Θ ρ -> exists ρ', eq_below n ρ ρ' /\ lens_nonneg ρ' /\ Q ρ') ->
    aall (fun ρ => Θ ρ /\ Q ρ) μ w <-> aall Θ μ w.
  Proof.
    intros n μ Θ Q w HI Hex. split; intros H ρ Hρ.
    - destruct (Hex ρ Hρ) as (ρ' & E & Hl & HQ).
      apply (wsem_veq ki _ _ w (view_below n μ ρ ρ' (inv_low n μ Θ HI) E)).
      apply H. split; [exact (inv_closed n μ Θ HI ρ ρ' Hρ E Hl) | exact HQ].
    - apply H, Hρ.
  Qed.

  Lemma sim_let : forall n μ Θ x h (Q : valuation -> Prop) w2 w1,
    Inv n μ Θ ->
    (forall ρ, Θ ρ -> (holds ki ρ h <-> Q ρ)) ->
    (forall ρ, Θ ρ -> exists ρ', eq_below n ρ ρ' /\ lens_nonneg ρ' /\ Q ρ') ->
    sim (fun ρ => Θ ρ /\ Q ρ) μ w2 w1 ->
    sim Θ μ (WAll x (WImp h w2)) w1.
  Proof.
    intros n μ Θ x h Q w2 w1 HI Hh Hex Hs. unfold sim.
    transitivity (vall (fun ρ => Θ ρ /\ Q ρ) w2); [exact (vall_imp Θ Q h w2 Hh) | ].
    transitivity (aall (fun ρ => Θ ρ /\ Q ρ) μ w1); [exact Hs | exact (aall_restrict n μ Θ Q w1 HI Hex)].
  Qed.

  (** [let tmp.n = …] with an integer result defined by [F]. *)
  Lemma sim_let_int : forall n μ Θ h (F : valuation -> Z) w2 w1,
    Inv n μ Θ ->
    (forall ρ, Θ ρ -> (holds ki ρ h <-> vint ρ (tmp_name n) = F ρ)) ->
    (forall ρ ρ', eq_below n ρ ρ' -> F ρ = F ρ') ->
    (Inv (S n) μ (fun ρ => Θ ρ /\ vint ρ (tmp_name n) = F ρ) ->
     sim (fun ρ => Θ ρ /\ vint ρ (tmp_name n) = F ρ) μ w2 w1) ->
    sim Θ μ (WAll (tmp_name n) (WImp h w2)) w1.
  Proof.
    intros n μ Θ h F w2 w1 HI Hh HF Hs.
    apply (sim_let n μ Θ _ h (fun ρ => vint ρ (tmp_name n) = F ρ)); [exact HI | exact Hh | | ].
    - intros ρ Hρ. exists (vset_int ρ (tmp_name n) (F ρ)).
      split; [apply eq_below_int, le_n | split; [apply vset_int_nonneg, (inv_nonneg n μ Θ HI ρ Hρ) | ]].
      rewrite vset_int_at. apply HF, eq_below_int, le_n.
    - apply Hs. apply (inv_and n (S n) μ Θ _ HI); [lia | ]. intros ρ ρ' E H.
      rewrite <- (HF ρ ρ' (eq_below_mono n (S n) ρ ρ' (le_S _ _ (le_n n)) E)), <- H.
      symmetry. apply (proj1 E), low_tmp. lia.
  Qed.

  (** The same with the length of an array result. *)
  Lemma sim_let_len : forall n μ Θ h (F : valuation -> Z) w2 w1,
    Inv n μ Θ ->
    (forall ρ, Θ ρ -> (holds ki ρ h <-> vlen ρ (tmp_name n) = F ρ)) ->
    (forall ρ ρ', eq_below n ρ ρ' -> F ρ = F ρ') ->
    (forall ρ, Θ ρ -> 0 <= F ρ) ->
    (Inv (S n) μ (fun ρ => Θ ρ /\ vlen ρ (tmp_name n) = F ρ) ->
     sim (fun ρ => Θ ρ /\ vlen ρ (tmp_name n) = F ρ) μ w2 w1) ->
    sim Θ μ (WAll (tmp_name n) (WImp h w2)) w1.
  Proof.
    intros n μ Θ h F w2 w1 HI Hh HF Hpos Hs.
    apply (sim_let n μ Θ _ h (fun ρ => vlen ρ (tmp_name n) = F ρ)); [exact HI | exact Hh | | ].
    - intros ρ Hρ. exists (vset_len ρ (tmp_name n) (F ρ)).
      split; [apply eq_below_len, le_n | split].
      + apply vset_len_nonneg; [exact (inv_nonneg n μ Θ HI ρ Hρ) | exact (Hpos ρ Hρ)].
      + rewrite vset_len_at. apply HF, eq_below_len, le_n.
    - apply Hs. apply (inv_and n (S n) μ Θ _ HI); [lia | ]. intros ρ ρ' E H.
      rewrite <- (HF ρ ρ' (eq_below_mono n (S n) ρ ρ' (le_S _ _ (le_n n)) E)), <- H.
      symmetry. apply (proj2 (proj2 E)), low_tmp. lia.
  Qed.

  (** A goal of algorithm 2 that always holds. *)
  Lemma sim_goal_true : forall Θ μ l g w2 w1,
    (forall ρ, holds ki ρ g) -> sim Θ μ w2 w1 -> sim Θ μ (WAnd (WGoal l g) w2) w1.
  Proof.
    intros Θ μ l g w2 w1 Hg Hs. unfold sim in *. rewrite <- Hs. unfold vall. cbn [wsem].
    split; [intros H ρ Hρ; apply (H ρ Hρ) | intros H ρ Hρ; split; [apply Hg | apply H, Hρ]].
  Qed.

  (** Two goals with one meaning; the rest may use the goal. *)
  Lemma sim_goal_cond : forall Θ μ l2 g2 l1 g1 w2 w1,
    (forall ρ, Θ ρ -> (holds ki ρ g2 <-> holds ki (view μ ρ) g1)) ->
    ((forall ρ, Θ ρ -> holds ki ρ g2) -> sim Θ μ w2 w1) ->
    sim Θ μ (WAnd (WGoal l2 g2) w2) (WAnd (WGoal l1 g1) w1).
  Proof.
    intros Θ μ l2 g2 l1 g1 w2 w1 Hg Hs. unfold sim, vall, aall in *. cbn [wsem]. split; intros H.
    - assert (G : forall ρ, Θ ρ -> holds ki ρ g2) by (intros ρ Hρ; apply (H ρ Hρ)).
      intros ρ Hρ. split; [apply Hg, G; exact Hρ | ].
      apply (proj1 (Hs G)); [intros ρ' Hρ'; apply (H ρ' Hρ') | exact Hρ].
    - assert (G : forall ρ, Θ ρ -> holds ki ρ g2) by (intros ρ Hρ; apply Hg; [exact Hρ | apply (H ρ Hρ)]).
      intros ρ Hρ. split; [apply G, Hρ | ].
      apply (proj2 (Hs G)); [intros ρ' Hρ'; apply (H ρ' Hρ') | exact Hρ].
  Qed.

  Lemma sim_goal : forall Θ μ l2 g2 l1 g1 w2 w1,
    (forall ρ, Θ ρ -> (holds ki ρ g2 <-> holds ki (view μ ρ) g1)) ->
    sim Θ μ w2 w1 -> sim Θ μ (WAnd (WGoal l2 g2) w2) (WAnd (WGoal l1 g1) w1).
  Proof. intros Θ μ l2 g2 l1 g1 w2 w1 Hg Hs. apply sim_goal_cond; [exact Hg | intros _; exact Hs]. Qed.

  Lemma sim_leaf : forall Θ μ l2 g2 l1 g1,
    (forall ρ, Θ ρ -> (holds ki ρ g2 <-> holds ki (view μ ρ) g1)) ->
    sim Θ μ (WGoal l2 g2) (WGoal l1 g1).
  Proof.
    intros Θ μ l2 g2 l1 g1 Hg. unfold sim, vall, aall. cbn [wsem].
    split; intros H ρ Hρ; apply (Hg ρ Hρ), H, Hρ.
  Qed.

  (** A hypothesis of algorithm 2 that always holds. *)
  Lemma sim_imp_true : forall Θ μ x h w2 w1,
    (forall ρ, holds ki ρ h) -> sim Θ μ w2 w1 -> sim Θ μ (WAll x (WImp h w2)) w1.
  Proof.
    intros Θ μ x h w2 w1 Hh Hs. unfold sim in *. rewrite <- Hs. unfold vall. cbn [wsem].
    split; [intros H ρ Hρ; apply (H ρ Hρ), Hh | intros H ρ Hρ _; apply H, Hρ].
  Qed.

  (** Steps of algorithm 1: a substitution, a new length, no change. *)
  Lemma sim_subst : forall Θ μ μ' s w2 k1,
    (forall ρ, Θ ρ -> veq (subst_val s (view μ ρ)) (view μ' ρ)) ->
    sim Θ μ' w2 k1 -> sim Θ μ w2 (wsubst s k1).
  Proof.
    intros Θ μ μ' s w2 k1 Hv Hs. unfold sim in *. rewrite Hs. unfold aall.
    split; intros H ρ Hρ.
    - apply wsem_wsubst. apply (wsem_veq ki _ _ k1 (Hv ρ Hρ)). apply H, Hρ.
    - apply (wsem_veq ki _ _ k1 (Hv ρ Hρ)). apply wsem_wsubst. apply H, Hρ.
  Qed.

  Lemma sim_node : forall Θ μ μ' a s w2 k1,
    (forall ρ, Θ ρ -> veq (vset_len (view μ ρ) a (teval (view μ ρ) s)) (view μ' ρ)) ->
    sim Θ μ' w2 k1 -> sim Θ μ w2 (wsubst_node (NLen a) s k1).
  Proof.
    intros Θ μ μ' a s w2 k1 Hv Hs. unfold sim in *. rewrite Hs. unfold aall.
    split; intros H ρ Hρ.
    - apply (proj2 (wsem_node ki _ a s k1)). apply (wsem_veq ki _ _ k1 (Hv ρ Hρ)). apply H, Hρ.
    - apply (wsem_veq ki _ _ k1 (Hv ρ Hρ)). apply (proj1 (wsem_node ki _ a s k1)). apply H, Hρ.
  Qed.

  Lemma sim_veq : forall Θ μ μ' w2 w1,
    (forall ρ, Θ ρ -> veq (view μ ρ) (view μ' ρ)) -> sim Θ μ' w2 w1 -> sim Θ μ w2 w1.
  Proof.
    intros Θ μ μ' w2 w1 Hv Hs. unfold sim in *. rewrite Hs. unfold aall.
    split; intros H ρ Hρ; apply (wsem_veq ki _ _ w1 (Hv ρ Hρ)), H, Hρ.
  Qed.

  (** A branch. *)
  Lemma sim_if : forall Θ μ h2 h1 w2a w2b w1a w1b,
    (forall ρ, Θ ρ -> (holds ki ρ h2 <-> holds ki (view μ ρ) h1)) ->
    sim (fun ρ => Θ ρ /\ holds ki (view μ ρ) h1) μ w2a w1a ->
    sim (fun ρ => Θ ρ /\ holds ki (view μ ρ) (FNot h1)) μ w2b w1b ->
    sim Θ μ (WAnd (WImp h2 w2a) (WImp (FNot h2) w2b)) (WAnd (WImp h1 w1a) (WImp (FNot h1) w1b)).
  Proof.
    intros Θ μ h2 h1 w2a w2b w1a w1b Hc Ha Hb. unfold sim, vall, aall in *. cbn [wsem holds] in *.
    split; intros H.
    - intros ρ Hρ. split; intros Hh.
      + apply (proj1 Ha); [ | split; assumption]. intros ρ' [Hρ' Hh']. apply (H ρ' Hρ'), Hc; assumption.
      + apply (proj1 Hb); [ | split; assumption]. intros ρ' [Hρ' Hh']. apply (H ρ' Hρ').
        intros X. apply Hh', Hc; assumption.
    - intros ρ Hρ. split; intros Hh.
      + apply (proj2 Ha); [ | split; [exact Hρ | apply Hc; assumption]].
        intros ρ' [Hρ' Hh']. apply (H ρ' Hρ'), Hh'.
      + apply (proj2 Hb); [ | split; [exact Hρ | intros X; apply Hh, Hc; assumption]].
        intros ρ' [Hρ' Hh']. apply (H ρ' Hρ'), Hh'.
  Qed.

  (** A call or a loop: the goal on entry, then the copies and the
      hypothesis on exit. *)
  Lemma sim_call : forall Θ μ μ' (Q : valuation -> Prop) l2 g2 l1 g1 r xs xs' h2 h1 s1 w2 k1,
    (forall ρ, Θ ρ -> (holds ki ρ g2 <-> holds ki (view μ ρ) g1)) ->
    (forall ρ, Θ ρ -> (holds ki ρ h2 <-> Q ρ)) ->
    (forall ρ, Θ ρ -> (holds ki (view μ ρ) h1 <-> Q ρ)) ->
    (forall ρ, veq (subst_val s1 (view μ ρ)) (view μ' ρ)) ->
    sim (fun ρ => Θ ρ /\ Q ρ) μ' w2 k1 ->
    sim Θ μ (WAnd (WGoal l2 g2) (WAll r (walls xs (WImp h2 w2))))
            (WAnd (WGoal l1 g1) (WAll r (walls xs' (WImp h1 (wsubst s1 k1))))).
  Proof.
    intros Θ μ μ' Q l2 g2 l1 g1 r xs xs' h2 h1 s1 w2 k1 Hg H2 H1 Hv Hs.
    apply sim_goal; [exact Hg | ]. unfold sim, vall, aall in *. cbn [wsem].
    split; intros H ρ Hρ.
    - apply wsem_walls. cbn [wsem]. intros Hh. apply wsem_wsubst.
      apply (wsem_veq ki _ _ k1 (Hv ρ)). apply (proj1 Hs); [ | split; [exact Hρ | apply H1; assumption]].
      intros ρ' [Hρ' HQ]. specialize (H ρ' Hρ'). apply wsem_walls in H. cbn [wsem] in H.
      apply H, H2; assumption.
    - apply wsem_walls. cbn [wsem]. intros Hh.
      apply (proj2 Hs); [ | split; [exact Hρ | apply H2; assumption]].
      intros ρ' [Hρ' HQ]. specialize (H ρ' Hρ'). apply wsem_walls in H. cbn [wsem] in H.
      apply (wsem_veq ki _ _ k1 (Hv ρ')). apply wsem_wsubst. apply H, H1; assumption.
  Qed.

  Lemma sim_all_r : forall Θ μ x w2 w1, sim Θ μ w2 w1 -> sim Θ μ w2 (WAll x w1).
  Proof. intros Θ μ x w2 w1 H. exact H. Qed.

  (** *** The current names *)

  (** The current name of an array is a name. *)
  Definition arrs (μ : cur) : Prop := forall y, assoc y Δ = Some TyArr -> exists w, cur_get μ y = AVar w.

  Lemma arrs_nil : arrs [].
  Proof. intros y _. exists y. reflexivity. Qed.

  Lemma inv_set : forall n μ Θ x a, Inv n μ Θ -> atom_low n a ->
    (assoc x Δ = Some TyArr -> exists w, a = AVar w) -> Inv n (cur_set μ x a) Θ.
  Proof.
    intros n μ Θ x a HI La Ha. apply (inv_mu n μ _ Θ HI).
    - intros y U Hy. destruct (string_dec y x) as [-> | Hne].
      + rewrite cur_get_set_eq. exact La.
      + rewrite (cur_get_set_neq μ x a y Hne). exact (inv_low n μ Θ HI y U Hy).
    - intros y Hy. destruct (string_dec y x) as [-> | Hne].
      + rewrite cur_get_set_eq. exact (Ha Hy).
      + rewrite (cur_get_set_neq μ x a y Hne). exact (inv_arr n μ Θ HI y Hy).
  Qed.

  Lemma inv_call : forall n μ Θ r X, Inv n μ Θ -> copy_base r = true -> Inv n (cur_call μ r X) Θ.
  Proof.
    intros n μ Θ r X HI Hr. apply (inv_mu n μ _ Θ HI).
    - intros y U Hy. destruct (in_dec string_dec y X) as [Hin | Hout].
      + rewrite (cur_get_call_in μ r X y Hin). cbn [atom_low]. apply low_class. intros j.
        rewrite (classify_copy r y Hr (proj2 (delta_var Δ HΔ y U Hy))). discriminate.
      + rewrite (cur_get_call_out μ r X y Hout). exact (inv_low n μ Θ HI y U Hy).
    - intros y Hy. destruct (in_dec string_dec y X) as [Hin | Hout].
      + rewrite (cur_get_call_in μ r X y Hin). eauto.
      + rewrite (cur_get_call_out μ r X y Hout). exact (inv_arr n μ Θ HI y Hy).
  Qed.

  (** The hypotheses of a triple, read in the view, at the start. *)
  Lemma inv_start : forall (H : list formula),
    Inv 0 [] (fun ρ => lens_nonneg ρ /\ Forall (holds ki (view [] ρ)) H).
  Proof.
    intros H.
    assert (Hlow : forall y U, assoc y Δ = Some U -> atom_low 0 (cur_get [] y)).
    { intros y U Hy. apply low_plain. exact (proj1 (delta_var Δ HΔ y U Hy)). }
    constructor.
    - intros ρ [Hl _]. exact Hl.
    - intros ρ ρ' [_ Hh] E Hl. split; [exact Hl | ].
      apply (Forall_impl _ (fun p Hp => proj1 (holds_veq ki _ _ p (view_below 0 [] ρ ρ' Hlow E)) Hp) Hh).
    - exact Hlow.
    - exact arrs_nil.
  Qed.

  Lemma view_state : forall μ ρ, arrs μ ->
    (forall y, assoc y Δ = Some TyInt -> vint (view μ ρ) y = aint ρ (cur_get μ y)) /\
    (forall y, assoc y Δ = Some TyArr -> exists w, cur_get μ y = AVar w /\ vlen (view μ ρ) y = vlen ρ w).
  Proof.
    intros μ ρ Harr. split; intros y Hy; [apply view_int, Hy | ].
    destruct (Harr y Hy) as (w & Ew). exists w. split; [exact Ew | ].
    rewrite (view_arr μ ρ y Hy), Ew. reflexivity.
  Qed.

  (** A formula over Δ under the layer of the current names. *)
  Lemma state_view : forall μ ρ s0 p, arrs μ -> scoped Δ p ->
    holds ki ρ (fsubst (bind_state Δ (fun y => y) (cur_get μ) s0) p) <-> holds ki (view μ ρ) p.
  Proof.
    intros μ ρ s0 p Harr Hp. destruct (view_state μ ρ Harr) as [Hi Ha].
    exact (state_layer Δ HΔ ki ρ (view μ ρ) (cur_get μ) s0 p Hp Hi Ha).
  Qed.

  (** At the start a formula over Δ reads the same in the view. *)
  Lemma view_nil_scoped : forall ρ p, scoped Δ p -> holds ki (view [] ρ) p <-> holds ki ρ p.
  Proof.
    intros ρ p Hp. rewrite <- (state_view [] ρ subst_empty p arrs_nil Hp), holds_subst.
    apply holds_veq. exact (bind_id_veq Δ ρ).
  Qed.

  (** The view of a valuation that is β but for the ghost names. *)
  Lemma view_back : forall ρ,
    (forall x, (forall y, classify x <> KGh y) -> vint ρ x = vint β x /\ vlen ρ x = vlen β x) ->
    (forall x, vbool ρ x = vbool β x) ->
    (forall y a, assoc y Δ = Some TyInt -> oimg m y = Some a -> aint ρ a = vint β (old_name y)) ->
    (forall y a, assoc y Δ = Some TyArr -> oimg m y = Some a -> alen ρ a = vlen β (old_name y)) ->
    veq (view [] ρ) β.
  Proof.
    intros ρ Hsame Hb Hoi Hol.
    assert (Hpl : forall x U, assoc x Δ = Some U -> vint ρ x = vint β x /\ vlen ρ x = vlen β x).
    { intros x U Hx. apply Hsame. intros y. rewrite (classify_plain x (proj1 (delta_var Δ HΔ x U Hx))). discriminate. }
    split; [ | split]; intros x; unfold view; cbn [vint vbool vlen]; [ | apply Hb | ].
    - destruct (assoc x Δ) as [U | ] eqn:Ex.
      + destruct U; exact (proj1 (Hpl x _ Ex)).
      + destruct (classify x) as [ | N | N | N | N | r0 y0 | y | y | ] eqn:Ec; try reflexivity;
          try (apply (Hsame x); intros y'; rewrite Ec; discriminate).
        destruct (assoc y Δ) as [[] | ] eqn:Ey; try reflexivity.
        destruct (oimg m y) as [a | ] eqn:Ea; [ | reflexivity].
        destruct (String.eqb x (old_name y)) eqn:E; [ | reflexivity].
        apply String.eqb_eq in E. subst x. exact (Hoi y a Ey Ea).
    - destruct (assoc x Δ) as [U | ] eqn:Ex.
      + destruct U; exact (proj2 (Hpl x _ Ex)).
      + destruct (classify x) as [ | N | N | N | N | r0 y0 | y | y | ] eqn:Ec; try reflexivity;
          try (apply (Hsame x); intros y'; rewrite Ec; discriminate).
        destruct (assoc y Δ) as [[] | ] eqn:Ey; try reflexivity.
        destruct (oimg m y) as [a | ] eqn:Ea; [ | reflexivity].
        destruct (String.eqb x (old_name y)) eqn:E; [ | reflexivity].
        apply String.eqb_eq in E. subst x. exact (Hol y a Ey Ea).
  Qed.
End Rel.
