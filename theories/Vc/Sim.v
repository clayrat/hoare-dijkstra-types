(** * The agreement of the two algorithms: the simulation

    The theorem behind [agree_obligations] of Contracts.v, for every
    command: the nested formula of algorithm 1, [wp c k], and the index
    of algorithm 2 on the translation, [windex (tr c n K)], hold in the
    same cases.  Both are formulas [wpf], and by [flatten_sem] of
    Logic/Wsem.v the validity of their obligations is their truth in
    every valuation with non-negative array lengths that satisfies the
    hypotheses; so the two formulas are compared, each over all such
    valuations of its side.  Not valuation by valuation: in one
    valuation the two may differ ([agree_not_pointwise] of
    Vc/AgreeAll.v).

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
      ([vmode]);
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

    ** The steps

    [trTerm_sim] and [tr_sim] go by induction on the term and the
    command, in continuation-passing style as the translation: the
    hypothesis is the relation for the continuations at every smaller Θ.
    A step of algorithm 1 is an equality of valuations: [x := t] is
    [view (μ[x ↦ a]) ρ = (view μ ρ)[x ↦ u]] where the atom [a] and the
    term [u] have one value; a call is the same with the copies; [pop]
    changes one length.  A formula of the program — a contract, an
    invariant, the stable context R — is over the state and [old], and
    its instance by the chain of substitutions of [gen] under ρ is the
    formula itself under [view μ ρ] ([state_layer], [two_layer],
    [loop_layer]).  No uniqueness of [rd.N] or [cl.N] is used: both
    formulas bind the same names in the same places.

    What the steps ask of the command is [wcmd_ok]: the variables have
    their types in Δ, the names of reads are [rd.N], conditions have no
    reads, a call names a procedure of the table with its contract in
    scope, a loop has its procedure and contract in the translation.
    The rules of the commands are written once, in [cmd_ok], with a
    parameter for the loop: [wcmd_ok] stops at a loop and asks
    [loop_fact] of it, [cgood] of Vc/Source.v reads the rules of its
    body instead.  Vc/Source.v derives [wcmd_ok] from [source_ok];
    Vc/AgreeAll.v applies the simulation to the three kinds of triples
    and gathers the lists. *)

From Stdlib Require Import String List Bool ZArith Lia Setoid.
Import ListNotations.
From Liquid.Common Require Import Assoc.
From Liquid.Logic Require Import Formula Subst Obligation.
From Liquid.Lang Require Import Typing(nu, tenv).
From Liquid.Refine Require Import Env(fnames, scoped, scoped_fv, scoped_intro, scoped_mono, scoped_names,
  names_of_iff, names_len_iff).
From Liquid.Refine Require Import Spec(aterm, abatom, bind_atom, inst_subst, res_subst, len_ty, pre_inst,
  post_inst, atom_type, cond_formula).
From Liquid.Refine Require Import Wp(wpf(..)).
From Liquid.Solver Require Import Diff(node(..), node_eqb, node_eqb_refl, node_eqb_false).
From Liquid.Solver Require Import Elim(tsubst_node, asubst_node, fsubst_node).
From Hoare.Logic Require Import Wpf Wsem.
From Hoare.Lang Require Import Names Syntax Typing.
From Hoare.HoareTy Require Import Spec Gen Index Env.
From Hoare.While Require Import Syntax Mod Known Translate.
From Hoare.Vc Require Import Term Wp Agree.

Local Open Scope Z_scope.
Local Open Scope list_scope.

(** ** Atoms in a valuation *)

Definition aint (ρ : valuation) (a : atom) : Z := teval ρ (aterm a).

Definition alen (ρ : valuation) (a : atom) : Z := match a with AVar w => vlen ρ w | _ => 0 end.

Lemma alen_nonneg : forall ρ a, lens_nonneg ρ -> 0 <= alen ρ a.
Proof. intros ρ a H. destruct a; cbn; first [apply H | lia]. Qed.

(** ** A term for the length of an array

    [fsubst_node (NLen a) s] of the rule of [pop] is the change of one
    length; [fsubst_node_holds] of lecture 9 covers only a term of the
    same value. *)

Lemma teval_len_node : forall ρ a s t,
  teval ρ (tsubst_node (NLen a) s t) = teval (vset_len ρ a (teval ρ s)) t.
Proof.
  intros ρ a s t. induction t as [x | z | t1 IH1 t2 IH2 | t1 IH1 t2 IH2 | k t IH | b];
    cbn [tsubst_node teval]; try congruence.
  - rewrite node_eqb_false by discriminate. reflexivity.
  - destruct (String.eqb_spec b a) as [-> | Hne].
    + rewrite node_eqb_refl. cbn. now rewrite String.eqb_refl.
    + rewrite node_eqb_false by congruence. cbn.
      destruct (String.eqb_spec b a); [contradiction | reflexivity].
Qed.

Lemma holds_len_node : forall ki ρ a s p,
  holds ki ρ (fsubst_node (NLen a) s p) <-> holds ki (vset_len ρ a (teval ρ s)) p.
Proof.
  intros ki ρ a s p.
  induction p as [t1 t2 | t1 t2 | t1 t2 | b | k us | p IHp q IHq | p IHp q IHq | p IHp];
    cbn [fsubst_node holds]; rewrite ?teval_len_node; try tauto.
  rewrite map_map.
  replace (map (fun u => aeval ρ (asubst_node (NLen a) s u)) us)
    with (map (aeval (vset_len ρ a (teval ρ s))) us); [tauto | ].
  apply map_ext. intros [t | b]; cbn; [now rewrite teval_len_node | destruct b; reflexivity].
Qed.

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

(** ** Names *)

Lemma gh_not_old : forall y y', gh_name y <> old_name y'.
Proof. intros y y' E. unfold gh_name, old_name, dotted in E. cbn in E. discriminate E. Qed.

Lemma gh_name_inj : forall y1 y2, gh_name y1 = gh_name y2 -> y1 = y2.
Proof. intros y1 y2 H. unfold gh_name, dotted in H. cbn in H. now injection H. Qed.

Lemma gh_not_plain : forall y, plain (gh_name y) = false.
Proof. intros y. apply plain_dotted. Qed.

Lemma tmp_name_inj : forall i j, tmp_name i = tmp_name j -> i = j.
Proof.
  intros i j E. apply (f_equal classify) in E. rewrite !classify_tmp in E. now injection E.
Qed.

(** The identity is injective. *)
Lemma id_inj : forall y1 y2 : string, (fun y => y) y1 = (fun y => y) y2 -> y1 = y2.
Proof. intros y1 y2 H. exact H. Qed.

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

Lemma eq_below_refl : forall n ρ, eq_below n ρ ρ.
Proof. intros n ρ. repeat split. Qed.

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

Lemma vset_int_at : forall ρ x z, vint (vset_int ρ x z) x = z.
Proof. intros ρ x z. unfold vset_int. cbn [vint]. now rewrite String.eqb_refl. Qed.

Lemma vset_len_at : forall ρ x z, vlen (vset_len ρ x z) x = z.
Proof. intros ρ x z. unfold vset_len. cbn [vlen]. now rewrite String.eqb_refl. Qed.

(** ** Modes: where the triple stands

    The main command has no [old]; in the body of a procedure [old.y] is
    the value of [y] on entry, the name [y] of the generator; in the
    body of a loop it is the ghost parameter [gh.y]. *)

Inductive vmode : Type := VMain | VProc | VLoop.

Definition oimg (m : vmode) (y : string) : option atom :=
  match m with VMain => None | VProc => Some (AVar y) | VLoop => Some (AVar (gh_name y)) end.

Definition inloop (m : vmode) : bool := match m with VLoop => true | _ => false end.

(** The scope of an invariant and of a stable context. *)
Definition ictx (m : vmode) (Δ : senv) : list (string * ty) :=
  match m with VMain => Δ | _ => Δ ++ old_ctx Δ end.

(** ** The state variables *)

Section Delta.
  Variable Δ : senv.
  Hypothesis HΔ : delta_ok Δ = true.

  Lemma delta_assoc : forall y U, In (y, U) Δ -> assoc y Δ = Some U.
  Proof. intros y U H. exact (nodup_in_assoc Δ y U (delta_ok_nodup Δ HΔ) H). Qed.

  Lemma delta_ty : forall y U, assoc y Δ = Some U -> U = TyInt \/ U = TyArr.
  Proof.
    intros y U H. apply assoc_some_In in H. pose proof HΔ as H0. unfold delta_ok in H0.
    apply andb_prop in H0 as [_ Hf]. rewrite forallb_forall in Hf. specialize (Hf _ H).
    apply andb_prop in Hf as [_ Hs]. cbn [snd] in Hs. destruct U; try discriminate Hs; auto.
  Qed.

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

Lemma call_subst_bool : forall D r X, s_bool (call_subst D r X) = [].
Proof.
  induction D as [|[y T] D IH]; intros r X; cbn [call_subst]; [reflexivity | ].
  destruct (memb y X); destruct T; cbn [rename add_int add_arr s_bool]; apply IH.
Qed.

(** ** The contracts of the primitives on the atoms of the translation *)

Lemma prim_pre_add : forall ki ρ a1 a2,
  holds ki ρ (pre_inst (prim_contract PAdd) (prim_params PAdd) [a1; a2]).
Proof. intros. exact eq_refl. Qed.

Lemma prim_post_add : forall ki ρ a1 a2 r,
  holds ki ρ (post_inst (prim_contract PAdd) (prim_params PAdd) (snd (prim_sig PAdd)) [a1; a2] r)
  <-> vint ρ r = aint ρ a1 + aint ρ a2.
Proof. intros. reflexivity. Qed.

Lemma prim_pre_sub : forall ki ρ a1 a2,
  holds ki ρ (pre_inst (prim_contract PSub) (prim_params PSub) [a1; a2]).
Proof. intros. exact eq_refl. Qed.

Lemma prim_post_sub : forall ki ρ a1 a2 r,
  holds ki ρ (post_inst (prim_contract PSub) (prim_params PSub) (snd (prim_sig PSub)) [a1; a2] r)
  <-> vint ρ r = aint ρ a1 - aint ρ a2.
Proof. intros. reflexivity. Qed.

Lemma prim_pre_length : forall ki ρ a,
  holds ki ρ (pre_inst (prim_contract PLength) (prim_params PLength) [a]).
Proof. intros. exact eq_refl. Qed.

Lemma prim_post_length : forall ki ρ t r,
  holds ki ρ (post_inst (prim_contract PLength) (prim_params PLength) (snd (prim_sig PLength)) [AVar t] r)
  <-> vint ρ r = vlen ρ t /\ 0 <= vint ρ r.
Proof. intros. reflexivity. Qed.

Lemma prim_pre_get : forall ki ρ t ai,
  holds ki ρ (pre_inst (prim_contract PGet) (prim_params PGet) [AVar t; ai])
  <-> 0 <= aint ρ ai /\ aint ρ ai < vlen ρ t.
Proof. intros. reflexivity. Qed.

Lemma prim_post_get : forall ki ρ t ai r,
  holds ki ρ (post_inst (prim_contract PGet) (prim_params PGet) (snd (prim_sig PGet)) [AVar t; ai] r).
Proof. intros. exact eq_refl. Qed.

Lemma prim_pre_set : forall ki ρ t ai av,
  holds ki ρ (pre_inst (prim_contract PSet) (prim_params PSet) [AVar t; ai; av])
  <-> 0 <= aint ρ ai /\ aint ρ ai < vlen ρ t.
Proof. intros. reflexivity. Qed.

Lemma prim_post_set : forall ki ρ t ai av r,
  holds ki ρ (post_inst (prim_contract PSet) (prim_params PSet) (snd (prim_sig PSet)) [AVar t; ai; av] r)
  <-> vlen ρ r = vlen ρ t.
Proof. intros. reflexivity. Qed.

Lemma prim_pre_pop : forall ki ρ t,
  holds ki ρ (pre_inst (prim_contract PPop) (prim_params PPop) [AVar t]) <-> 0 < vlen ρ t.
Proof. intros. reflexivity. Qed.

Lemma prim_post_pop : forall ki ρ t r,
  holds ki ρ (post_inst (prim_contract PPop) (prim_params PPop) (snd (prim_sig PPop)) [AVar t] r)
  <-> vlen ρ r = vlen ρ t - 1.
Proof. intros. reflexivity. Qed.

(** ** Pure terms *)

Lemma wpTerm_pure : forall sc t k, pure t = true -> wpTerm sc t k = k (pterm t).
Proof.
  intros sc t. induction t as [x | z | t1 IH1 t2 IH2 | t1 IH1 t2 IH2 | a | r a i IH]; intros k H;
    cbn [wpTerm pterm]; try reflexivity; cbn [pure] in H; try discriminate H.
  - apply andb_prop in H as [H1 H2]. now rewrite IH1, IH2.
  - apply andb_prop in H as [H1 H2]. now rewrite IH1, IH2.
Qed.

Lemma Forall_iff : forall {A} (F G : A -> Prop) l,
  (forall x, In x l -> (F x <-> G x)) -> Forall F l <-> Forall G l.
Proof.
  intros A F G l H. rewrite !Forall_forall. split; intros K x Hx; apply (H x Hx), K, Hx.
Qed.

Lemma NoDup_map_filter : forall {A B} (f : A -> B) (g : A -> bool) l,
  NoDup (map f l) -> NoDup (map f (filter g l)).
Proof.
  intros A B f g l. induction l as [|a l IH]; cbn; intros H; [constructor | ].
  inversion H as [|? ? Hn Hnd]; subst. destruct (g a); cbn; [ | exact (IH Hnd)].
  constructor; [ | exact (IH Hnd)]. intros Hin. apply Hn.
  apply in_map_iff in Hin as (x & E & Hx). apply filter_In in Hx as [Hx _].
  apply in_map_iff. eauto.
Qed.

Lemma assoc_filter_fst : forall (g : string -> bool) (D : senv) y U,
  assoc y D = Some U -> g y = true -> assoc y (filter (fun p => g (fst p)) D) = Some U.
Proof.
  intros g D y U. induction D as [|[x T] D IH]; cbn [assoc filter fst]; intros H Hg; [discriminate H | ].
  destruct (String.eqb y x) eqn:E.
  - apply String.eqb_eq in E. subst x. rewrite Hg. cbn [assoc]. now rewrite String.eqb_refl.
  - destruct (g x); [cbn [assoc]; rewrite E | ]; exact (IH H Hg).
Qed.

Lemma uses_old_in : forall fs p y, In p fs -> In (old_name y) (fnames p) -> uses_old fs y = true.
Proof.
  intros fs p y Hp Hn. unfold uses_old. apply existsb_exists. exists p. split; [exact Hp | apply memb_In, Hn].
Qed.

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

Lemma holds_subst2 : forall ki σ s ρ p,
  holds ki ρ (fsubst σ (fsubst s p)) <-> holds ki (subst_val s (subst_val σ ρ)) p.
Proof. intros ki σ s ρ p. rewrite !holds_subst. reflexivity. Qed.

Lemma holds_fand_not : forall ki ρ p q, holds ki ρ (fand p (FNot q)) <-> holds ki ρ p /\ ~ holds ki ρ q.
Proof. intros ki ρ p q. rewrite holds_fand. reflexivity. Qed.

Lemma holds_post_split : forall ki σ s ρ p q,
  holds ki ρ (fsubst σ (fsubst s (fand p (FNot q)))) <->
  holds ki ρ (fsubst σ (fsubst s p)) /\ ~ holds ki ρ (fsubst σ (fsubst s q)).
Proof. intros ki σ s ρ p q. rewrite !holds_subst2. apply holds_fand_not. Qed.

Lemma holds_names : forall ki ρ1 ρ2 p,
  (forall x, In x (fnames p) -> vint ρ1 x = vint ρ2 x /\ vbool ρ1 x = vbool ρ2 x /\ vlen ρ1 x = vlen ρ2 x) ->
  holds ki ρ1 p <-> holds ki ρ2 p.
Proof.
  intros ki ρ1 ρ2 p H. apply holds_agree.
  assert (H' : forall x, In x (fvars p) \/ In x (fbvars p) \/ In x (flens p) ->
             vint ρ1 x = vint ρ2 x /\ vbool ρ1 x = vbool ρ2 x /\ vlen ρ1 x = vlen ρ2 x).
  { intros x Hx. apply H. unfold fnames. rewrite !in_app_iff. exact Hx. }
  split; [ | split]; intros x Hx;
    [ exact (proj1 (H' x (or_introl Hx)))
    | exact (proj1 (proj2 (H' x (or_intror (or_introl Hx)))))
    | exact (proj2 (proj2 (H' x (or_intror (or_intror Hx))))) ].
Qed.

(** ** The simulation *)

Section Sim.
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
    assert (Hn : forall ρ, wsem ki (view μ ρ) (wsubst_node (NLen a) s k1)
                           <-> wsem ki (vset_len (view μ ρ) a (teval (view μ ρ) s)) k1).
    { intros ρ. apply wsem_wmap. intros p. apply holds_len_node. }
    split; intros H ρ Hρ.
    - apply Hn. apply (wsem_veq ki _ _ k1 (Hv ρ Hρ)). apply H, Hρ.
    - apply (wsem_veq ki _ _ k1 (Hv ρ Hρ)). apply Hn. apply H, Hρ.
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

  (** *** The translation *)

  Variable P : prog.
  Variable Sp : hspec.
  Variable procs : list wproc.
  Variable Rs : rtable.
  Variable scope : string.

  Local Notation wi := (windex P Sp Δ scope).

  (** [let tmp.n = read y] for an integer [y]. *)
  Lemma sim_read_int : forall n μ Θ Γ y e ψ w1,
    Inv n μ Θ -> assoc y Δ = Some TyInt ->
    (forall Θ', Inv (S n) μ Θ' -> (forall ρ, Θ' ρ -> Θ ρ) ->
       (forall ρ, Θ' ρ -> vint ρ (tmp_name n) = vint (view μ ρ) y) ->
       sim Θ' μ (wi ((tmp_name n, TyInt) :: Γ) μ e ψ) w1) ->
    sim Θ μ (wi Γ μ (ERead (tmp_name n) y e) ψ) w1.
  Proof.
    intros n μ Θ Γ y e ψ w1 HI Hy Hk. cbn [windex]. unfold state_type. rewrite Hy. cbn [read_hyp].
    apply (sim_let_int n μ Θ _ (fun ρ => aint ρ (cur_get μ y))); [exact HI | | | ].
    - intros ρ _. reflexivity.
    - intros ρ ρ' E. exact (aint_below n _ ρ ρ' (inv_low n μ Θ HI y TyInt Hy) E).
    - intros HI'. apply Hk; [exact HI' | intros ρ [H _]; exact H | ].
      intros ρ [_ H]. rewrite H. symmetry. apply view_int, Hy.
  Qed.

  (** [let tmp.n = read a] for an array [a]. *)
  Lemma sim_read_arr : forall n μ Θ Γ a e ψ w1,
    Inv n μ Θ -> assoc a Δ = Some TyArr ->
    (forall Θ', Inv (S n) μ Θ' -> (forall ρ, Θ' ρ -> Θ ρ) ->
       (forall ρ, Θ' ρ -> vlen ρ (tmp_name n) = vlen (view μ ρ) a) ->
       sim Θ' μ (wi ((tmp_name n, TyArr) :: Γ) μ e ψ) w1) ->
    sim Θ μ (wi Γ μ (ERead (tmp_name n) a e) ψ) w1.
  Proof.
    intros n μ Θ Γ a e ψ w1 HI Ha Hk. destruct (inv_arr n μ Θ HI a Ha) as (w & Ew).
    pose proof (inv_low n μ Θ HI a TyArr Ha) as Lw. rewrite Ew in Lw. cbn [atom_low] in Lw.
    cbn [windex]. unfold state_type. rewrite Ha, Ew. cbn [read_hyp].
    apply (sim_let_len n μ Θ _ (fun ρ => vlen ρ w)); [exact HI | | | | ].
    - intros ρ _. reflexivity.
    - intros ρ ρ' E. exact (proj2 (proj2 E) w Lw).
    - intros ρ Hρ. exact (inv_nonneg n μ Θ HI ρ Hρ w).
    - intros HI'. apply Hk; [exact HI' | intros ρ [H _]; exact H | ].
      intros ρ [_ H]. rewrite H, (view_arr μ ρ a Ha), Ew. reflexivity.
  Qed.

  (** A primitive with an integer result [tmp.n], defined by [F]. *)
  Lemma sim_prim_int : forall n μ Θ Γ p args e ψ (F : valuation -> Z) w1,
    Inv n μ Θ ->
    (forall ρ, holds ki ρ (pre_inst (prim_contract p) (prim_params p) args)) ->
    (forall ρ, Θ ρ ->
       (holds ki ρ (post_inst (prim_contract p) (prim_params p) (snd (prim_sig p)) args (tmp_name n))
        <-> vint ρ (tmp_name n) = F ρ)) ->
    (forall ρ ρ', eq_below n ρ ρ' -> F ρ = F ρ') ->
    (forall Θ', Inv (S n) μ Θ' -> (forall ρ, Θ' ρ -> Θ ρ) ->
       (forall ρ, Θ' ρ -> vint ρ (tmp_name n) = F ρ) ->
       sim Θ' μ (wi ((tmp_name n, snd (prim_sig p)) :: Γ) μ e ψ) w1) ->
    sim Θ μ (wi Γ μ (EPrim (tmp_name n) p args e) ψ) w1.
  Proof.
    intros n μ Θ Γ p args e ψ F w1 HI Hpre Hpost HF Hk. cbn [windex].
    apply sim_goal_true; [exact Hpre | ].
    apply (sim_let_int n μ Θ _ F); [exact HI | exact Hpost | exact HF | ].
    intros HI'. apply Hk; [exact HI' | intros ρ [H _]; exact H | intros ρ [_ H]; exact H].
  Qed.

  (** *** Terms *)

  Fixpoint wterm_ok (t : wterm) : Prop :=
    match t with
    | WVar x => assoc x Δ = Some TyInt
    | WNum _ => True
    | WAdd t1 t2 | WSub t1 t2 => wterm_ok t1 /\ wterm_ok t2
    | WLen a => assoc a Δ = Some TyArr
    | WGet r a i => (exists N, r = rd_name N) /\ assoc a Δ = Some TyArr /\ wterm_ok i
    end.

  Lemma trTerm_sim : forall t, wterm_ok t ->
    forall n k2 k1 Γ μ Θ ψ, Inv n μ Θ ->
    (forall n' Γ' Θ' a, (n <= n')%nat -> Inv n' μ Θ' -> (forall ρ, Θ' ρ -> Θ ρ) -> atom_low n' a ->
       (forall ρ, Θ' ρ -> aint ρ a = teval (view μ ρ) (pterm t)) ->
       sim Θ' μ (wi Γ' μ (k2 a n') ψ) (k1 (pterm t))) ->
    sim Θ μ (wi Γ μ (trTerm t n k2) ψ) (wpTerm scope t k1).
  Proof.
    induction t as [x | z | t1 IH1 t2 IH2 | t1 IH1 t2 IH2 | a | r a i IH];
      intros Hok n k2 k1 Γ μ Θ ψ HI Hk; cbn [wterm_ok] in Hok; cbn [trTerm wpTerm pterm] in *.
    - apply (sim_read_int n μ Θ Γ x _ ψ _ HI Hok). intros Θ' HI' Hs Hv.
      apply (Hk (S n) _ Θ' (AVar (tmp_name n))); [lia | exact HI' | exact Hs | apply low_tmp; lia | exact Hv].
    - apply (Hk n Γ Θ (ANum z)); [lia | exact HI | auto | exact I | intros; reflexivity].
    - destruct Hok as [Hok1 Hok2].
      apply (IH1 Hok1 n _ (fun u1 => wpTerm scope t2 (fun u2 => k1 (TAdd u1 u2))) Γ μ Θ ψ HI).
      intros n1 Γ1 Θ1 a1 Hn1 HI1 Hs1 La1 Ha1. cbv beta.
      apply (IH2 Hok2 n1 _ (fun u2 => k1 (TAdd (pterm t1) u2)) Γ1 μ Θ1 ψ HI1).
      intros n2 Γ2 Θ2 a2 Hn2 HI2 Hs2 La2 Ha2. cbv beta.
      apply (sim_prim_int n2 μ Θ2 Γ2 PAdd [a1; a2] _ ψ (fun ρ => aint ρ a1 + aint ρ a2) _ HI2).
      + intros ρ. apply prim_pre_add.
      + intros ρ _. apply prim_post_add.
      + intros ρ ρ' E.
        rewrite (aint_below n2 a1 ρ ρ' (atom_low_mono n1 n2 a1 Hn2 La1) E), (aint_below n2 a2 ρ ρ' La2 E).
        reflexivity.
      + intros Θ3 HI3 Hs3 Hv.
        apply (Hk (S n2) _ Θ3 (AVar (tmp_name n2))); [lia | exact HI3 | | apply low_tmp; lia | ].
        * intros ρ Hρ. apply Hs1, Hs2, Hs3, Hρ.
        * intros ρ Hρ. cbn [teval]. rewrite <- (Ha1 ρ (Hs2 ρ (Hs3 ρ Hρ))), <- (Ha2 ρ (Hs3 ρ Hρ)).
          exact (Hv ρ Hρ).
    - destruct Hok as [Hok1 Hok2].
      apply (IH1 Hok1 n _ (fun u1 => wpTerm scope t2 (fun u2 => k1 (TSub u1 u2))) Γ μ Θ ψ HI).
      intros n1 Γ1 Θ1 a1 Hn1 HI1 Hs1 La1 Ha1. cbv beta.
      apply (IH2 Hok2 n1 _ (fun u2 => k1 (TSub (pterm t1) u2)) Γ1 μ Θ1 ψ HI1).
      intros n2 Γ2 Θ2 a2 Hn2 HI2 Hs2 La2 Ha2. cbv beta.
      apply (sim_prim_int n2 μ Θ2 Γ2 PSub [a1; a2] _ ψ (fun ρ => aint ρ a1 - aint ρ a2) _ HI2).
      + intros ρ. apply prim_pre_sub.
      + intros ρ _. apply prim_post_sub.
      + intros ρ ρ' E.
        rewrite (aint_below n2 a1 ρ ρ' (atom_low_mono n1 n2 a1 Hn2 La1) E), (aint_below n2 a2 ρ ρ' La2 E).
        reflexivity.
      + intros Θ3 HI3 Hs3 Hv.
        apply (Hk (S n2) _ Θ3 (AVar (tmp_name n2))); [lia | exact HI3 | | apply low_tmp; lia | ].
        * intros ρ Hρ. apply Hs1, Hs2, Hs3, Hρ.
        * intros ρ Hρ. cbn [teval]. rewrite <- (Ha1 ρ (Hs2 ρ (Hs3 ρ Hρ))), <- (Ha2 ρ (Hs3 ρ Hρ)).
          exact (Hv ρ Hρ).
    - apply (sim_read_arr n μ Θ Γ a _ ψ _ HI Hok). intros Θ1 HI1 Hs1 Hv1.
      apply (sim_prim_int (S n) μ Θ1 _ PLength [AVar (tmp_name n)] _ ψ (fun ρ => vlen ρ (tmp_name n)) _ HI1).
      + intros ρ. apply prim_pre_length.
      + intros ρ Hρ. pose proof (inv_nonneg (S n) μ Θ1 HI1 ρ Hρ (tmp_name n)) as Hl.
        split; [intros H; apply prim_post_length in H; tauto | ].
        intros E. apply prim_post_length. split; [exact E | rewrite E; exact Hl].
      + intros ρ ρ' E. apply (proj2 (proj2 E)), low_tmp. lia.
      + intros Θ2 HI2 Hs2 Hv2.
        apply (Hk (S (S n)) _ Θ2 (AVar (tmp_name (S n)))); [lia | exact HI2 | | apply low_tmp; lia | ].
        * intros ρ Hρ. apply Hs1, Hs2, Hρ.
        * intros ρ Hρ. cbn [teval]. rewrite <- (Hv1 ρ (Hs2 ρ Hρ)). exact (Hv2 ρ Hρ).
    - destruct Hok as ((N & ->) & Ha & Hi).
      apply (IH Hi n _ (fun u => WAnd (WGoal (LPre scope (prim_name PGet) (rd_name N)) (bounds u a))
                                    (WAll (rd_name N) (k1 (TVar (rd_name N))))) Γ μ Θ ψ HI).
      intros n1 Γ1 Θ1 ai Hn1 HI1 Hs1 Lai Hai. cbv beta.
      apply (sim_read_arr n1 μ Θ1 Γ1 a _ ψ _ HI1 Ha). intros Θ2 HI2 Hs2 Hv2.
      cbn [windex]. apply sim_goal.
      + intros ρ Hρ. split; intros H.
        * apply prim_pre_get in H. cbn [bounds holds teval].
          rewrite <- (Hai ρ (Hs2 ρ Hρ)), <- (Hv2 ρ Hρ). exact H.
        * apply prim_pre_get. cbn [bounds holds teval] in H.
          rewrite <- (Hai ρ (Hs2 ρ Hρ)), <- (Hv2 ρ Hρ) in H. exact H.
      + apply sim_imp_true; [intros ρ; apply prim_post_get | ]. apply sim_all_r.
        apply (Hk (S n1) _ Θ2 (AVar (rd_name N))); [lia | exact HI2 | | | ].
        * intros ρ Hρ. apply Hs1, Hs2, Hρ.
        * apply low_class. intros j. rewrite classify_rd. discriminate.
        * intros ρ Hρ. symmetry. apply view_rd.
  Qed.

  (** *** Conditions *)

  Definition wcond_ok (b : wcond) : Prop :=
    cond_pure b = true /\
    match b with WLt t1 t2 | WLe t1 t2 | WEq t1 t2 => wterm_ok t1 /\ wterm_ok t2 end.

  Lemma two_sim : forall t1 t2, pure t1 = true -> pure t2 = true -> wterm_ok t1 -> wterm_ok t2 ->
    forall n (k2 : atom -> atom -> nat -> expr) k1 Γ μ Θ ψ, Inv n μ Θ ->
    (forall n' Γ' Θ' a1 a2, (n <= n')%nat -> Inv n' μ Θ' -> (forall ρ, Θ' ρ -> Θ ρ) ->
       (forall ρ, Θ' ρ -> aint ρ a1 = teval (view μ ρ) (pterm t1) /\ aint ρ a2 = teval (view μ ρ) (pterm t2)) ->
       sim Θ' μ (wi Γ' μ (k2 a1 a2 n') ψ) k1) ->
    sim Θ μ (wi Γ μ (trTerm t1 n (fun a1 n1 => trTerm t2 n1 (fun a2 n2 => k2 a1 a2 n2))) ψ) k1.
  Proof.
    intros t1 t2 Hp1 Hp2 Hok1 Hok2 n k2 k1 Γ μ Θ ψ HI Hk.
    pose proof (trTerm_sim t1 Hok1 n (fun a1 n1 => trTerm t2 n1 (fun a2 n2 => k2 a1 a2 n2))
                  (fun _ => k1) Γ μ Θ ψ HI) as H.
    rewrite (wpTerm_pure scope t1 _ Hp1) in H. apply H. clear H.
    intros n1 Γ1 Θ1 a1 Hn1 HI1 Hs1 _ Ha1. cbv beta.
    pose proof (trTerm_sim t2 Hok2 n1 (fun a2 n2 => k2 a1 a2 n2) (fun _ => k1) Γ1 μ Θ1 ψ HI1) as H.
    rewrite (wpTerm_pure scope t2 _ Hp2) in H. apply H. clear H.
    intros n2 Γ2 Θ2 a2 Hn2 HI2 Hs2 _ Ha2. cbv beta.
    apply (Hk n2 Γ2 Θ2 a1 a2); [lia | exact HI2 | intros ρ Hρ; apply Hs1, Hs2, Hρ | ].
    intros ρ Hρ. split; [apply Ha1, Hs2, Hρ | apply Ha2, Hρ].
  Qed.

  Lemma trCond_sim : forall b, wcond_ok b ->
    forall n k2 k1 Γ μ Θ ψ, Inv n μ Θ ->
    (forall n' Γ' Θ' cnd, (n <= n')%nat -> Inv n' μ Θ' -> (forall ρ, Θ' ρ -> Θ ρ) ->
       (forall ρ, Θ' ρ -> (holds ki ρ (cond_formula cnd) <-> holds ki (view μ ρ) (wcond_formula b))) ->
       sim Θ' μ (wi Γ' μ (k2 cnd n') ψ) k1) ->
    sim Θ μ (wi Γ μ (trCond b n k2) ψ) k1.
  Proof.
    intros b [Hp Hok] n k2 k1 Γ μ Θ ψ HI Hk.
    destruct b as [t1 t2 | t1 t2 | t1 t2]; cbn [cond_pure] in Hp; apply andb_prop in Hp as [Hp1 Hp2];
      destruct Hok as [Hok1 Hok2]; cbv beta iota zeta delta [trCond];
      [ apply (two_sim t1 t2 Hp1 Hp2 Hok1 Hok2 n (fun a1 a2 => k2 (CCmp CLt a1 a2)) k1 Γ μ Θ ψ HI)
      | apply (two_sim t1 t2 Hp1 Hp2 Hok1 Hok2 n (fun a1 a2 => k2 (CCmp CLe a1 a2)) k1 Γ μ Θ ψ HI)
      | apply (two_sim t1 t2 Hp1 Hp2 Hok1 Hok2 n (fun a1 a2 => k2 (CCmp CEq a1 a2)) k1 Γ μ Θ ψ HI) ];
      intros n' Γ' Θ' a1 a2 Hn HI' Hs Ha; cbv beta;
      apply (Hk n' Γ' Θ' _ Hn HI' Hs); intros ρ Hρ; destruct (Ha ρ Hρ) as [E1 E2];
      cbn [cond_formula wcond_formula holds]; unfold aint in E1, E2; rewrite E1, E2; reflexivity.
  Qed.

  (** A condition reads the variables of Δ only. *)
  Lemma pterm_agree : forall t ρ1 ρ2, wterm_ok t -> pure t = true ->
    (forall y, assoc y Δ = Some TyInt -> vint ρ1 y = vint ρ2 y) ->
    (forall y, assoc y Δ = Some TyArr -> vlen ρ1 y = vlen ρ2 y) ->
    teval ρ1 (pterm t) = teval ρ2 (pterm t).
  Proof.
    intros t ρ1 ρ2 Hok Hp Hi Hl.
    induction t as [x | z | t1 IH1 t2 IH2 | t1 IH1 t2 IH2 | a | r a i IH];
      cbn [wterm_ok pure pterm teval] in *; try discriminate Hp.
    - apply Hi, Hok.
    - reflexivity.
    - apply andb_prop in Hp as [Hp1 Hp2]. destruct Hok as [Hok1 Hok2]. now rewrite IH1, IH2.
    - apply andb_prop in Hp as [Hp1 Hp2]. destruct Hok as [Hok1 Hok2]. now rewrite IH1, IH2.
    - apply Hl, Hok.
  Qed.

  Lemma wcond_agree : forall b ρ1 ρ2, wcond_ok b ->
    (forall y, assoc y Δ = Some TyInt -> vint ρ1 y = vint ρ2 y) ->
    (forall y, assoc y Δ = Some TyArr -> vlen ρ1 y = vlen ρ2 y) ->
    holds ki ρ1 (wcond_formula b) <-> holds ki ρ2 (wcond_formula b).
  Proof.
    intros b ρ1 ρ2 [Hp Hok] Hi Hl.
    destruct b as [t1 t2 | t1 t2 | t1 t2]; cbn [cond_pure] in Hp; apply andb_prop in Hp as [Hp1 Hp2];
      destruct Hok as [Hok1 Hok2]; cbn [wcond_formula holds];
      rewrite (pterm_agree t1 ρ1 ρ2 Hok1 Hp1 Hi Hl), (pterm_agree t2 ρ1 ρ2 Hok2 Hp2 Hi Hl); reflexivity.
  Qed.

  (** *** Calls of procedures *)

  (** A function of the translation without parameters and its contract. *)
  Definition fun_fact (f : string) (c : hcontract) : Prop :=
    (exists fd, find_fun f P = Some fd /\ fd_params fd = [] /\ fd_ret fd = TyUnit) /\ hcontract_of Sp f = c.

  Definition proc_fact (p : string) (pr : wproc) : Prop :=
    fun_fact p (mkHC [] (pr_pre pr) (pr_post pr) (pr_mod pr)) /\
    Forall (scoped Δ) (pr_pre pr) /\ scoped ((nu, TyUnit) :: Δ ++ old_ctx Δ) (pr_post pr).

  Lemma sim_proc_call : forall n μ Θ Γ r p pr e ψ k1,
    Inv n μ Θ -> copy_base r = true -> proc_fact p pr ->
    (forall Θ', Inv n (cur_call μ r (pr_mod pr)) Θ' -> (forall ρ, Θ' ρ -> Θ ρ) ->
       sim Θ' (cur_call μ r (pr_mod pr)) (wi ((r, TyUnit) :: Γ) (cur_call μ r (pr_mod pr)) e ψ) k1) ->
    sim Θ μ (wi Γ μ (ECall r p [] [] e) ψ)
      (WAnd (WGoal (LPre scope p r) (fconj (pr_pre pr)))
            (WAll r (walls (map (copy_name r) (pr_mod pr))
               (WImp (fsubst (call_subst Δ r (pr_mod pr)) (pr_post pr))
                     (wsubst (copy_subst Δ r (pr_mod pr)) k1))))).
  Proof.
    intros n μ Θ Γ r p pr e ψ k1 HI Hr (((fd & Hfd & Hps & Hret) & Hc) & Hpre & Hpost) Hk.
    cbn [windex]. rewrite Hfd. cbv beta iota. rewrite Hc, Hps, Hret. cbn [hc_mod].
    apply (sim_call Θ μ (cur_call μ r (pr_mod pr))
             (fun ρ => holds ki (view μ ρ) (fsubst (call_subst Δ r (pr_mod pr)) (pr_post pr)))).
    - intros ρ _. unfold call_pre. cbn [hc_pre]. rewrite !holds_fconj, Forall_map. apply Forall_iff.
      intros q Hq. cbv beta.
      apply state_view; [exact (inv_arr n μ Θ HI) | exact (proj1 (Forall_forall _ _) Hpre q Hq)].
    - intros ρ _. exact (call_post_view μ ρ r (pr_mod pr) (pr_post pr) (inv_arr n μ Θ HI) Hr Hpost).
    - intros ρ _. reflexivity.
    - intros ρ. apply view_copies, Hr.
    - apply Hk; [apply inv_call; [apply inv_view, HI | exact Hr] | intros ρ [H _]; exact H].
  Qed.

  (** *** Loops *)

  Lemma gv_delta : forall c y U, assoc y (ghost_vars Δ Rs c) = Some U -> assoc y Δ = Some U.
  Proof.
    intros c y U H. apply assoc_some_In in H. unfold ghost_vars in H. apply filter_In in H as [H _].
    exact (delta_assoc Δ HΔ y U H).
  Qed.

  Lemma gv_ty : forall c y U, In (y, U) (ghost_vars Δ Rs c) -> U = TyInt \/ U = TyArr.
  Proof.
    intros c y U H. unfold ghost_vars in H. apply filter_In in H as [H _].
    exact (delta_ty Δ HΔ y U (delta_assoc Δ HΔ y U H)).
  Qed.

  Lemma gv_uses : forall c y U, assoc y Δ = Some U -> uses_old (loop_facts Rs c) y = true ->
    assoc y (ghost_vars Δ Rs c) = Some U.
  Proof.
    intros c y U Hy Hu. unfold ghost_vars.
    exact (assoc_filter_fst (uses_old (loop_facts Rs c)) Δ y U Hy Hu).
  Qed.

  (** The ghost argument of a loop for [gh.y] is the entry value of [y]. *)
  Lemma gimg_oimg : forall y a, var_name y = true -> oimg m y = Some a -> gimg (inloop m) y = a.
  Proof.
    intros y a Hv H. unfold gimg, ghost_atom. destruct m; cbn [oimg inloop] in *; [discriminate H | | ].
    - rewrite (classify_old y Hv). now injection H.
    - rewrite (classify_gh y Hv). now injection H.
  Qed.

  Lemma ghosts_view : forall c ρ s y U a, assoc y (ghost_vars Δ Rs c) = Some U -> oimg m y = Some a ->
    match U with
    | TyInt => aint ρ a = vint (subst_val (bind_state (ghost_vars Δ Rs c) gh_name (gimg (inloop m)) s) ρ) (gh_name y)
    | _ => alen ρ a = vlen (subst_val (bind_state (ghost_vars Δ Rs c) gh_name (gimg (inloop m)) s) ρ) (gh_name y)
    end.
  Proof.
    intros c ρ s y U a Hy Ha. pose proof (gv_delta c y U Hy) as Hd.
    destruct (delta_var Δ HΔ y U Hd) as [_ Hv]. pose proof (gimg_oimg y a Hv Ha) as Eg.
    destruct (delta_ty Δ HΔ y U Hd) as [-> | ->].
    - rewrite (layer_int _ gh_name (gimg (inloop m)) s ρ y gh_name_inj Hy), Eg. reflexivity.
    - assert (Ew : exists w, a = AVar w).
      { unfold oimg in Ha. destruct m; [discriminate Ha | injection Ha as <-; eauto | injection Ha as <-; eauto]. }
      destruct Ew as (w & ->).
      rewrite (layer_arr _ gh_name (gimg (inloop m)) s ρ y w gh_name_inj Hy Eg). reflexivity.
  Qed.

  (** A formula of a loop under the substitutions of its contract:
      [old.y ↦ gh.y], then the current names and the ghost arguments. *)
  Lemma loop_formula : forall c ρ μ s0 p,
    arrs μ -> scoped (ictx m Δ) p ->
    (forall y, In (old_name y) (fnames p) -> uses_old (loop_facts Rs c) y = true) ->
    (forall y U a, assoc y (ghost_vars Δ Rs c) = Some U -> oimg m y = Some a ->
       match U with
       | TyInt => aint ρ a = vint (subst_val s0 ρ) (gh_name y)
       | _ => alen ρ a = vlen (subst_val s0 ρ) (gh_name y)
       end) ->
    holds ki ρ (fsubst (bind_state Δ (fun y => y) (cur_get μ) s0) (fsubst (old_to_gh (ghost_vars Δ Rs c)) p))
    <-> holds ki (view μ ρ) p.
  Proof.
    intros c ρ μ s0 p Harr Hsc Hold Hs0. destruct (view_state μ ρ Harr) as [Hi Ha].
    apply (loop_layer Δ HΔ ki (ictx m Δ) (ghost_vars Δ Rs c) ρ (view μ ρ) (cur_get μ) s0 p Hsc (gv_ty c));
      [ | exact Hi | exact Ha].
    intros x U Hin Hx.
    assert (Hcase : assoc x Δ = Some U \/ (m <> VMain /\ exists y, x = old_name y /\ assoc y Δ = Some U)).
    { destruct m; cbn [ictx] in Hin; [left; exact (delta_assoc Δ HΔ x U Hin) | | ];
        (apply in_app_or in Hin as [Hin | Hin]; [left; exact (delta_assoc Δ HΔ x U Hin) | right; split; [discriminate | ]];
         unfold old_ctx in Hin; apply in_map_iff in Hin as ([y T] & E & Hy); cbn [fst snd] in E;
         injection E as <- <-; exists y; split; [reflexivity | exact (delta_assoc Δ HΔ y T Hy)]). }
    destruct Hcase as [Hd | (Hm & y & -> & Hy)]; [left; exact Hd | right].
    exists y. split; [reflexivity | ].
    pose proof (gv_uses c y U Hy (Hold y Hx)) as Hg. split; [exact Hg | ].
    assert (Ea : exists a, oimg m y = Some a).
    { unfold oimg. destruct m; [exfalso; apply Hm; reflexivity | eauto | eauto]. }
    destruct Ea as (a & Ea). specialize (Hs0 y U a Hg Ea).
    destruct (delta_ty Δ HΔ y U Hy) as [-> | ->].
    - rewrite (view_old_int μ ρ y a Hy Ea). exact Hs0.
    - rewrite (view_old_arr μ ρ y a Hy Ea). exact Hs0.
  Qed.

  (** The condition of a loop under the same substitutions. *)
  Lemma loop_cond : forall c ρ μ s0 b, arrs μ -> wcond_ok b ->
    holds ki ρ (fsubst (bind_state Δ (fun y => y) (cur_get μ) s0)
                  (fsubst (old_to_gh (ghost_vars Δ Rs c)) (wcond_formula b)))
    <-> holds ki (view μ ρ) (wcond_formula b).
  Proof.
    intros c ρ μ s0 b Harr Hb. rewrite holds_subst2. destruct (view_state μ ρ Harr) as [Hi Ha].
    assert (Hmiss : forall y U, assoc y Δ = Some U ->
              forall y', has y' (ghost_vars Δ Rs c) = true -> y <> old_name y').
    { intros y U Hy y' _ E. destruct (delta_var Δ HΔ y U Hy) as [Hp _].
      rewrite E, old_not_plain in Hp. discriminate Hp. }
    rewrite (old_to_gh_state _ (gv_ty c)).
    apply (wcond_agree b _ _ Hb).
    - intros y Hy.
      rewrite (proj1 (layer_miss _ old_name _ subst_empty _ y (Hmiss y TyInt Hy))), subst_empty_int.
      pose proof (layer_int Δ (fun y => y) (cur_get μ) s0 ρ y id_inj Hy) as E. cbn beta in E.
      rewrite E. symmetry. apply Hi, Hy.
    - intros y Hy.
      rewrite (proj2 (layer_miss _ old_name _ subst_empty _ y (Hmiss y TyArr Hy))), subst_empty_len.
      destruct (Ha y Hy) as (w & Ew & El).
      pose proof (layer_arr Δ (fun y => y) (cur_get μ) s0 ρ y w id_inj Hy Ew) as E. cbn beta in E.
      rewrite E. symmetry. exact El.
  Qed.

  Lemma loop_post_formula : forall c ρ μ s0 inv b, arrs μ -> wcond_ok b -> scoped (ictx m Δ) inv ->
    (forall y, In (old_name y) (fnames inv) -> uses_old (loop_facts Rs c) y = true) ->
    (forall y U a, assoc y (ghost_vars Δ Rs c) = Some U -> oimg m y = Some a ->
       match U with
       | TyInt => aint ρ a = vint (subst_val s0 ρ) (gh_name y)
       | _ => alen ρ a = vlen (subst_val s0 ρ) (gh_name y)
       end) ->
    holds ki ρ (fsubst (bind_state Δ (fun y => y) (cur_get μ) s0)
                  (fsubst (old_to_gh (ghost_vars Δ Rs c)) (fand inv (FNot (wcond_formula b)))))
    <-> holds ki (view μ ρ) (fand inv (FNot (wcond_formula b))).
  Proof.
    intros c ρ μ s0 inv b Harr Hb Hsc Hold Hs0.
    rewrite holds_post_split, holds_fand_not, (loop_formula c ρ μ s0 inv Harr Hsc Hold Hs0),
      (loop_cond c ρ μ s0 b Harr Hb).
    reflexivity.
  Qed.

  (** A hypothesis of the body of a loop procedure, at its start. *)
  Lemma loop_hyp_view : forall c ρ p, m = VLoop -> scoped (ictx m Δ) p ->
    (forall y, In (old_name y) (fnames p) -> uses_old (loop_facts Rs c) y = true) ->
    holds ki ρ (fsubst (old_to_gh (ghost_vars Δ Rs c)) p) <-> holds ki (view [] ρ) p.
  Proof.
    intros c ρ p Hm Hsc Hold.
    transitivity (holds ki ρ (fsubst (bind_state Δ (fun y => y) (cur_get []) subst_empty)
                               (fsubst (old_to_gh (ghost_vars Δ Rs c)) p))).
    - rewrite (holds_subst ki (bind_state Δ (fun y => y) (cur_get []) subst_empty)).
      apply holds_veq, veq_sym. exact (bind_id_veq Δ ρ).
    - apply (loop_formula c ρ [] subst_empty p arrs_nil Hsc Hold).
      intros y U a Hy Ha. rewrite Hm in Ha. cbn [oimg] in Ha. injection Ha as <-.
      destruct U; reflexivity.
  Qed.

  (** The procedure of a loop, its contract, the scope of I and R. *)
  Definition loop_fact (c : cmd) : Prop :=
    match c with
    | CWhile _ lp _ inv _ =>
        fun_fact lp (loop_contract procs Δ Rs c) /\ Forall (scoped (ictx m Δ)) (inv :: known_R Rs lp)
    | _ => True
    end.

  (** The precondition of the procedure of a loop at its call is I ∧ R. *)
  Lemma loop_pre_view : forall r lp b inv body μ ρ gs,
    arrs μ -> Forall (scoped (ictx m Δ)) (inv :: known_R Rs lp) ->
    gs = ghost_args (inloop m) (ghost_vars Δ Rs (CWhile r lp b inv body)) ->
    holds ki ρ (call_pre Δ μ (loop_contract procs Δ Rs (CWhile r lp b inv body)) [] [] gs)
    <-> holds ki (view μ ρ) (fconj (inv :: known_R Rs lp)).
  Proof.
    intros r lp b inv body μ ρ gs Harr Hsc ->.
    unfold call_pre, call_args. cbn [loop_contract hc_pre hc_ghost inst_subst].
    rewrite bind_ghosts_state, !holds_fconj, !Forall_map. apply Forall_iff. intros p Hp. cbv beta.
    apply (loop_formula (CWhile r lp b inv body) ρ μ _ p Harr).
    - exact (proj1 (Forall_forall _ _) Hsc p Hp).
    - intros y Hy. apply (uses_old_in _ p y); [ | exact Hy]. cbn [loop_facts].
      destruct Hp as [<- | Hp]; [now left | right; apply in_or_app; now left].
    - intros y U a Hy Ha. exact (ghosts_view (CWhile r lp b inv body) ρ subst_empty y U a Hy Ha).
  Qed.

  (** Its postcondition after the call is I ∧ ¬b. *)
  Lemma loop_post_view : forall r lp b inv body μ0 μ ρ x gs,
    arrs μ -> wcond_ok b -> Forall (scoped (ictx m Δ)) (inv :: known_R Rs lp) ->
    gs = ghost_args (inloop m) (ghost_vars Δ Rs (CWhile r lp b inv body)) ->
    holds ki ρ (call_post Δ μ0 μ (loop_contract procs Δ Rs (CWhile r lp b inv body)) [] TyUnit [] gs x)
    <-> holds ki (view μ ρ) (fand inv (FNot (wcond_formula b))).
  Proof.
    intros r lp b inv body μ0 μ ρ x gs Harr Hb Hsc ->.
    unfold call_post, call_args. cbn [loop_contract hc_post hc_ghost inst_subst res_subst bind_atom].
    rewrite bind_ghosts_state.
    apply (loop_post_formula (CWhile r lp b inv body) ρ μ _ inv b Harr Hb (Forall_inv Hsc)).
    - intros y Hy. apply (uses_old_in _ inv y); [cbn [loop_facts]; now left | exact Hy].
    - intros y U a Hy Ha.
      pose proof (ghosts_view (CWhile r lp b inv body) ρ subst_empty y U a Hy Ha) as G.
      destruct (layer_miss Δ old_name (cur_get μ0)
                  (bind_state (ghost_vars Δ Rs (CWhile r lp b inv body)) gh_name (gimg (inloop m)) subst_empty)
                  ρ (gh_name y) (fun y' _ => gh_not_old y y')) as [Ei El].
      destruct U; cbv iota in G |- *; rewrite ?Ei, ?El; exact G.
  Qed.

  (** The same postcondition at the end of the body of the loop. *)
  Lemma loop_ret_view : forall r lp b inv body μ ρ,
    m = VLoop -> arrs μ -> wcond_ok b -> Forall (scoped (ictx m Δ)) (inv :: known_R Rs lp) ->
    holds ki ρ (ret_goal Δ μ TyUnit AUnit (hc_post (loop_contract procs Δ Rs (CWhile r lp b inv body))))
    <-> holds ki (view μ ρ) (fand inv (FNot (wcond_formula b))).
  Proof.
    intros r lp b inv body μ ρ Hm Harr Hb Hsc.
    unfold ret_goal. cbn [loop_contract hc_post bind_atom].
    apply (loop_post_formula (CWhile r lp b inv body) ρ μ _ inv b Harr Hb (Forall_inv Hsc)).
    - intros y Hy. apply (uses_old_in _ inv y); [cbn [loop_facts]; now left | exact Hy].
    - intros y U a Hy Ha. rewrite Hm in Ha. cbn [oimg] in Ha. injection Ha as <-.
      destruct (layer_miss Δ old_name (fun y => AVar y) subst_empty ρ (gh_name y)
                  (fun y' _ => gh_not_old y y')) as [Ei El].
      destruct U; cbv iota; rewrite ?Ei, ?El; reflexivity.
  Qed.

  Lemma sim_loop_call : forall n μ Θ Γ r lp b inv body e ψ k1,
    Inv n μ Θ -> copy_base r = true -> wcond_ok b -> loop_fact (CWhile r lp b inv body) ->
    (forall Θ', Inv n (cur_call μ r (wmods procs body)) Θ' -> (forall ρ, Θ' ρ -> Θ ρ) ->
       sim Θ' (cur_call μ r (wmods procs body))
           (wi ((r, TyUnit) :: Γ) (cur_call μ r (wmods procs body)) e ψ) k1) ->
    sim Θ μ (wi Γ μ (ECall r lp [] (ghost_args (inloop m) (ghost_vars Δ Rs (CWhile r lp b inv body))) e) ψ)
      (WAnd (WGoal (LPre scope lp r) (fconj (inv :: known_R Rs lp)))
            (WAll r (walls (map (copy_name r) (wmods procs body))
               (WImp (fsubst (copy_subst Δ r (wmods procs body)) (fand inv (FNot (wcond_formula b))))
                     (wsubst (copy_subst Δ r (wmods procs body)) k1))))).
  Proof.
    intros n μ Θ Γ r lp b inv body e ψ k1 HI Hr Hb (((fd & Hfd & Hps & Hret) & Hc) & Hsc) Hk.
    cbn [windex]. rewrite Hfd. cbv beta iota. rewrite Hc, Hps, Hret.
    replace (hc_mod (loop_contract procs Δ Rs (CWhile r lp b inv body))) with (wmods procs body) by reflexivity.
    apply (sim_call Θ μ (cur_call μ r (wmods procs body))
             (fun ρ => holds ki (view μ ρ)
                         (fsubst (copy_subst Δ r (wmods procs body)) (fand inv (FNot (wcond_formula b)))))).
    - intros ρ _. exact (loop_pre_view r lp b inv body μ ρ _ (inv_arr n μ Θ HI) Hsc eq_refl).
    - intros ρ _. cbv beta.
      etransitivity;
        [ exact (loop_post_view r lp b inv body μ (cur_call μ r (wmods procs body)) ρ r _
                   (inv_arr n _ _ (inv_call n μ Θ r (wmods procs body) HI Hr)) Hb Hsc eq_refl) | ].
      rewrite holds_subst. apply holds_veq, veq_sym, view_copies, Hr.
    - intros ρ _. reflexivity.
    - intros ρ. apply view_copies, Hr.
    - apply Hk; [apply inv_call; [apply inv_view, HI | exact Hr] | intros ρ [H _]; exact H].
  Qed.

  (** The call of the loop at the end of its body: the goal is I, R
      holds as on entry, and the postcondition of the call is that of
      the body. *)
  Lemma sim_loop_tail : forall n μ Θ Γ r lp b inv body gs l,
    m = VLoop -> Inv n μ Θ -> copy_base r = true -> wcond_ok b -> loop_fact (CWhile r lp b inv body) ->
    gs = ghost_args (inloop m) (ghost_vars Δ Rs (CWhile r lp b inv body)) ->
    (forall ρ, Θ ρ -> Forall (holds ki (view μ ρ)) (known_R Rs lp)) ->
    sim Θ μ (wi Γ μ (ECall r lp [] gs (ERet AUnit)) (hc_post (loop_contract procs Δ Rs (CWhile r lp b inv body))))
            (WGoal l inv).
  Proof.
    intros n μ Θ Γ r lp b inv body gs l Hm HI Hr Hb (((fd & Hfd & Hps & Hret) & Hc) & Hsc) Hgs HR.
    cbn [windex]. rewrite Hfd. cbv beta iota. rewrite Hc, Hps, Hret.
    replace (hc_mod (loop_contract procs Δ Rs (CWhile r lp b inv body))) with (wmods procs body) by reflexivity.
    pose proof (inv_arr n μ Θ HI) as Harr.
    pose proof (inv_arr n _ _ (inv_call n μ Θ r (wmods procs body) HI Hr)) as Harr'.
    unfold sim, vall, aall. cbn [wsem]. split.
    - intros H ρ Hρ. destruct (H ρ Hρ) as [Hpre _].
      apply (proj1 (loop_pre_view r lp b inv body μ ρ gs Harr Hsc Hgs)) in Hpre.
      apply (proj1 (holds_fconj ki _ _)) in Hpre. exact (Forall_inv Hpre).
    - intros H ρ Hρ. split.
      + apply (proj2 (loop_pre_view r lp b inv body μ ρ gs Harr Hsc Hgs)). apply (proj2 (holds_fconj ki _ _)).
        constructor; [exact (H ρ Hρ) | exact (HR ρ Hρ)].
      + apply (proj2 (wsem_walls ki ρ _ _)). cbn [wsem]. intros Hpost.
        apply (proj1 (loop_post_view r lp b inv body μ _ ρ r gs Harr' Hb Hsc Hgs)) in Hpost.
        apply (proj2 (loop_ret_view r lp b inv body _ ρ Hm Harr' Hb Hsc)). exact Hpost.
  Qed.

  (** *** Commands *)

  (** The rules of a command, one for each constructor: the types of
      its variables, the forms of the names it binds, the procedure of a
      call in the translation.  They are written once; the two readings
      of a command differ at a loop only, and there [L] decides: it
      takes the loop and what the rules say of its body. *)
  Fixpoint cmd_ok (L : cmd -> Prop -> Prop) (c : cmd) : Prop :=
    match c with
    | CSkip => True
    | CAssign x t =>
        (assoc x Δ = Some TyInt /\ wterm_ok t) \/
        (assoc x Δ = Some TyArr /\ exists b, t = WVar b /\ assoc b Δ = Some TyArr)
    | CSet a i t => assoc a Δ = Some TyArr /\ wterm_ok i /\ wterm_ok t
    | CPop a => assoc a Δ = Some TyArr
    | CSeq c1 c2 => cmd_ok L c1 /\ cmd_ok L c2
    | CIf b c1 c2 => wcond_ok b /\ cmd_ok L c1 /\ cmd_ok L c2
    | CWhile r _ b _ body => copy_base r = true /\ wcond_ok b /\ L c (cmd_ok L body)
    | CCall r p => copy_base r = true /\ exists pr, find_proc p procs = Some pr /\ proc_fact p pr
    end.

  (** What the simulation needs of a command: its loops are not entered,
      a loop has its procedure and its contract in the translation
      ([loop_fact]).  The body of a loop is another triple.  The other
      reading, [cgood] of Vc/Source.v, enters the bodies and asks
      nothing of the procedures of the loops. *)
  Definition wcmd_ok (c : cmd) : Prop := cmd_ok (fun c' _ => loop_fact c') c.

  Lemma tr_sim : forall il, il = inloop m -> forall c, wcmd_ok c ->
    forall n K k1 Γ μ Θ ψ, Inv n μ Θ ->
    (forall n' Γ' μ' Θ', Inv n' μ' Θ' -> (forall ρ, Θ' ρ -> Θ ρ) ->
       (forall y, ~ In y (wmod procs c) -> cur_get μ' y = cur_get μ y) ->
       sim Θ' μ' (wi Γ' μ' (K n') ψ) k1) ->
    sim Θ μ (wi Γ μ (tr Δ Rs il c n K) ψ) (wp procs Δ Rs true scope c k1).
  Proof.
    intros il ->.
    induction c as [ | x t | a i t | a | c1 IH1 c2 IH2 | b c1 IH1 c2 IH2 | r lp b inv body _ | r p];
      intros Hok n K k1 Γ μ Θ ψ HI HK; cbn [wcmd_ok cmd_ok] in Hok; cbn [tr wp wmod] in *.
    - apply (HK n Γ μ Θ HI); [auto | reflexivity].
    - destruct Hok as [[Hx Ht] | [Hx (b & -> & Hb)]].
      + replace (state_type Δ x) with TyInt by (unfold state_type; now rewrite Hx). cbv beta iota.
        apply (trTerm_sim t Ht n _ (fun u => wsubst (add_int x u subst_empty) k1) Γ μ Θ ψ HI).
        intros n' Γ' Θ' a Hn HI' Hs La Ha. cbv beta. cbn [windex].
        apply (sim_subst Θ' μ (cur_set μ x a)).
        * intros ρ Hρ. apply (view_assign μ ρ x (pterm t) a Hx). symmetry. apply Ha, Hρ.
        * apply (HK n' Γ' (cur_set μ x a) Θ'); [ | exact Hs | ].
          -- apply inv_set; [exact HI' | exact La | intros E; congruence].
          -- intros y Hy. apply cur_get_set_neq. intros ->. apply Hy. now left.
      + replace (state_type Δ x) with TyArr by (unfold state_type; now rewrite Hx). cbv beta iota.
        cbn [trTerm]. apply (sim_read_arr n μ Θ Γ b _ ψ _ HI Hb). intros Θ' HI' Hs Hv. cbn [windex].
        destruct (inv_arr n μ Θ HI b Hb) as (w & Ew).
        apply (sim_subst Θ' μ (cur_set μ x (AVar (tmp_name n)))).
        * intros ρ Hρ. apply (view_assign_arr μ ρ x b w (tmp_name n) Hx Hb Ew).
          rewrite (Hv ρ Hρ), (view_arr μ ρ b Hb), Ew. reflexivity.
        * apply (HK (S n) _ (cur_set μ x (AVar (tmp_name n))) Θ'); [ | exact Hs | ].
          -- apply inv_set; [exact HI' | apply low_tmp; lia | intros _; eauto].
          -- intros y Hy. apply cur_get_set_neq. intros ->. apply Hy. now left.
    - destruct Hok as (Ha & Hi & Ht).
      apply (trTerm_sim i Hi n _
               (fun u => wpTerm scope t (fun _ => WAnd (WGoal (LPre scope (prim_name PSet) a) (bounds u a)) k1))
               Γ μ Θ ψ HI).
      intros n1 Γ1 Θ1 ai Hn1 HI1 Hs1 Lai Hai. cbv beta.
      apply (trTerm_sim t Ht n1 _
               (fun _ => WAnd (WGoal (LPre scope (prim_name PSet) a) (bounds (pterm i) a)) k1) Γ1 μ Θ1 ψ HI1).
      intros n2 Γ2 Θ2 av Hn2 HI2 Hs2 Lav Hav. cbv beta.
      apply (sim_read_arr n2 μ Θ2 Γ2 a _ ψ _ HI2 Ha). intros Θ3 HI3 Hs3 Hv3.
      cbn [windex]. apply sim_goal.
      + intros ρ Hρ. split; intros H.
        * apply prim_pre_set in H. cbn [bounds holds teval].
          rewrite <- (Hai ρ (Hs2 ρ (Hs3 ρ Hρ))), <- (Hv3 ρ Hρ). exact H.
        * apply prim_pre_set. cbn [bounds holds teval] in H.
          rewrite <- (Hai ρ (Hs2 ρ (Hs3 ρ Hρ))), <- (Hv3 ρ Hρ) in H. exact H.
      + apply (sim_let_len (S n2) μ Θ3 _ (fun ρ => vlen ρ (tmp_name n2))); [exact HI3 | | | | ].
        * intros ρ _. apply prim_post_set.
        * intros ρ ρ' E. apply (proj2 (proj2 E)), low_tmp. lia.
        * intros ρ Hρ. exact (inv_nonneg (S n2) μ Θ3 HI3 ρ Hρ (tmp_name n2)).
        * intros HI4.
          apply (sim_veq _ μ (cur_set μ a (AVar (tmp_name (S n2))))).
          -- intros ρ [Hρ E]. apply (view_set μ ρ a _ Ha). rewrite E, (Hv3 ρ Hρ). apply view_arr, Ha.
          -- apply (HK (S (S n2)) _ (cur_set μ a (AVar (tmp_name (S n2)))) _).
             ++ apply inv_set; [exact HI4 | apply low_tmp; lia | intros _; eauto].
             ++ intros ρ [Hρ _]. apply Hs1, Hs2, Hs3, Hρ.
             ++ intros y Hy. apply cur_get_set_neq. intros ->. apply Hy. now left.
    - apply (sim_read_arr n μ Θ Γ a _ ψ _ HI Hok). intros Θ1 HI1 Hs1 Hv1.
      cbn [windex]. apply sim_goal_cond.
      + intros ρ Hρ. split; intros H.
        * apply prim_pre_pop in H. cbn [holds teval]. rewrite <- (Hv1 ρ Hρ). exact H.
        * apply prim_pre_pop. cbn [holds teval] in H. rewrite <- (Hv1 ρ Hρ) in H. exact H.
      + intros G.
        apply (sim_let_len (S n) μ Θ1 _ (fun ρ => vlen ρ (tmp_name n) - 1)); [exact HI1 | | | | ].
        * intros ρ _. apply prim_post_pop.
        * intros ρ ρ' E. rewrite (proj2 (proj2 E) (tmp_name n) (low_tmp (S n) n (le_n _))). reflexivity.
        * intros ρ Hρ. pose proof (proj1 (prim_pre_pop ki ρ (tmp_name n)) (G ρ Hρ)). lia.
        * intros HI2.
          apply (sim_node _ μ (cur_set μ a (AVar (tmp_name (S n))))).
          -- intros ρ [Hρ E]. apply (view_pop μ ρ a _ Hok).
             rewrite E, (Hv1 ρ Hρ), (view_arr μ ρ a Hok). reflexivity.
          -- apply (HK (S (S n)) _ (cur_set μ a (AVar (tmp_name (S n)))) _).
             ++ apply inv_set; [exact HI2 | apply low_tmp; lia | intros _; eauto].
             ++ intros ρ [Hρ _]. apply Hs1, Hρ.
             ++ intros y Hy. apply cur_get_set_neq. intros ->. apply Hy. now left.
    - destruct Hok as [H1 H2].
      apply (IH1 H1 n _ (wp procs Δ Rs true scope c2 k1) Γ μ Θ ψ HI).
      intros n1 Γ1 μ1 Θ1 HI1 Hs1 Hf1. cbv beta.
      apply (IH2 H2 n1 K k1 Γ1 μ1 Θ1 ψ HI1).
      intros n2 Γ2 μ2 Θ2 HI2 Hs2 Hf2.
      apply (HK n2 Γ2 μ2 Θ2 HI2); [intros ρ Hρ; apply Hs1, Hs2, Hρ | ].
      intros y Hy. rewrite Hf2, Hf1; [reflexivity | | ]; intros Hin; apply Hy, in_or_app; auto.
    - destruct Hok as (Hb & H1 & H2).
      apply (trCond_sim b Hb n _ _ Γ μ Θ ψ HI).
      intros n1 Γ1 Θ1 cnd Hn1 HI1 Hs1 Hc. cbv beta. cbn [windex].
      apply sim_if; [exact Hc | | ].
      + apply (IH1 H1 n1 K k1 Γ1 μ _ ψ (inv_view n1 μ Θ1 _ HI1)).
        intros n2 Γ2 μ2 Θ2 HI2 Hs2 Hf2.
        apply (HK n2 Γ2 μ2 Θ2 HI2); [intros ρ Hρ; apply Hs1, (proj1 (Hs2 ρ Hρ)) | ].
        intros y Hy. apply Hf2. intros Hin. apply Hy, in_or_app. now left.
      + apply (IH2 H2 n1 K k1 Γ1 μ _ ψ (inv_view n1 μ Θ1 _ HI1)).
        intros n2 Γ2 μ2 Θ2 HI2 Hs2 Hf2.
        apply (HK n2 Γ2 μ2 Θ2 HI2); [intros ρ Hρ; apply Hs1, (proj1 (Hs2 ρ Hρ)) | ].
        intros y Hy. apply Hf2. intros Hin. apply Hy, in_or_app. now right.
    - destruct Hok as (Hr & Hb & Hf). unfold entry_goal. cbv beta iota.
      apply (sim_loop_call n μ Θ Γ r lp b inv body (K n) ψ k1 HI Hr Hb Hf).
      intros Θ' HI' Hs. apply (HK n _ _ Θ' HI' Hs).
      intros y Hy. apply cur_get_call_out. unfold wmods. intros Hin. apply Hy.
      apply nodup_In in Hin. exact Hin.
    - destruct Hok as (Hr & pr & Hfind & Hfact). rewrite Hfind. cbv beta iota.
      apply (sim_proc_call n μ Θ Γ r p pr (K n) ψ k1 HI Hr Hfact).
      intros Θ' HI' Hs. apply (HK n _ _ Θ' HI' Hs).
      intros y Hy. apply cur_get_call_out. unfold proc_mod in Hy. rewrite Hfind in Hy. exact Hy.
  Qed.

  (** *** Triples *)

  (** A triple: the body of the main command or of a procedure. *)
  Lemma triple_sim : forall c post Θ n μ Γ,
    wcmd_ok c -> Inv n μ Θ ->
    (forall μ' ρ, arrs μ' -> (holds ki ρ (ret_goal Δ μ' TyUnit AUnit post) <-> holds ki (view μ' ρ) post)) ->
    sim Θ μ (wi Γ μ (tr Δ Rs (inloop m) c n (fun _ => ERet AUnit)) post)
        (wp procs Δ Rs true scope c (WGoal (LResult scope) post)).
  Proof.
    intros c post Θ n μ Γ Hok HI Hret.
    apply (tr_sim (inloop m) eq_refl c Hok n _ _ Γ μ Θ post HI). intros n' Γ' μ' Θ' HI' _ _. cbv beta.
    cbn [windex]. apply sim_leaf. intros ρ _. exact (Hret μ' ρ (inv_arr n' μ' Θ' HI')).
  Qed.

  Lemma ret_main : forall post μ ρ, scoped Δ post -> arrs μ ->
    holds ki ρ (ret_goal Δ μ TyUnit AUnit post) <-> holds ki (view μ ρ) post.
  Proof. intros post μ ρ Hp Harr. unfold ret_goal. cbn [bind_atom]. apply state_view; assumption. Qed.

  Lemma ret_proc : forall post μ ρ, m = VProc -> scoped ((nu, TyUnit) :: Δ ++ old_ctx Δ) post -> arrs μ ->
    holds ki ρ (ret_goal Δ μ TyUnit AUnit post) <-> holds ki (view μ ρ) post.
  Proof.
    intros post μ ρ Hm Hp Harr. unfold ret_goal. cbn [bind_atom].
    assert (Eo : forall y, oimg m y = Some (AVar y)) by (intros y; rewrite Hm; reflexivity).
    destruct (view_state μ ρ Harr) as [Hi Ha].
    apply (two_layer Δ HΔ ki ρ (view μ ρ) (cur_get μ) (fun y => AVar y) post Hp).
    - intros y Hy. split; [apply Hi, Hy | exact (view_old_int μ ρ y (AVar y) Hy (Eo y))].
    - intros y Hy. destruct (Ha y Hy) as (w & Ew & El). exists w, y.
      split; [exact Ew | split; [reflexivity | split; [exact El | ]]].
      exact (view_old_arr μ ρ y (AVar y) Hy (Eo y)).
  Qed.

  (** The body of the procedure of a loop: its condition, then the body
      of the loop and the call of the loop, or the end. *)
  Lemma loop_body_sim : forall r lp b inv body Θ l1 l2,
    m = VLoop -> copy_base r = true -> wcond_ok b -> loop_fact (CWhile r lp b inv body) -> wcmd_ok body ->
    (forall p y, In p (known_R Rs lp) -> In y (wmod procs body) -> ~ In y (fnames p)) ->
    Inv 0 [] Θ ->
    (forall ρ, Θ ρ -> Forall (holds ki (view [] ρ)) (known_R Rs lp)) ->
    sim Θ [] (wi [] [] (loop_body Δ Rs (CWhile r lp b inv body))
                (hc_post (loop_contract procs Δ Rs (CWhile r lp b inv body))))
      (WAnd (WImp (wcond_formula b) (wp procs Δ Rs true scope body (WGoal l1 inv)))
            (WImp (FNot (wcond_formula b)) (WGoal l2 (fand inv (FNot (wcond_formula b)))))).
  Proof.
    intros r lp b inv body Θ l1 l2 Hm Hr Hb Hf Hbody HK2 HI HR.
    pose proof Hf as [_ Hsc].
    assert (Etrue : true = inloop m) by (rewrite Hm; reflexivity).
    cbn [loop_body].
    apply (trCond_sim b Hb 0 _ _ [] [] Θ _ HI).
    intros n1 Γ1 Θ1 cnd _ HI1 Hs1 Hc. cbv beta. cbn [windex].
    apply sim_if; [exact Hc | | ].
    - apply (tr_sim true Etrue body Hbody n1 _ _ Γ1 [] _ _ (inv_view n1 [] Θ1 _ HI1)).
      intros n2 Γ2 μ2 Θ2 HI2 Hs2 Hf2. cbv beta.
      apply (sim_loop_tail n2 μ2 Θ2 Γ2 r lp b inv body _ l1 Hm HI2 Hr Hb Hf).
      + rewrite ghost_args_self, Hm. reflexivity.
      + intros ρ Hρ. pose proof (HR ρ (Hs1 ρ (proj1 (Hs2 ρ Hρ)))) as HR0.
        apply Forall_forall. intros p Hp. rewrite Forall_forall in HR0. specialize (HR0 p Hp).
        apply (holds_names ki (view μ2 ρ) (view [] ρ) p); [ | exact HR0].
        intros x Hx. split; [ | split; [reflexivity | ]].
        * apply view_mu_int. intros _. apply Hf2. intros Hin. exact (HK2 p x Hp Hin Hx).
        * apply view_mu_len. intros _. apply Hf2. intros Hin. exact (HK2 p x Hp Hin Hx).
    - apply sim_leaf. intros ρ _. exact (loop_ret_view r lp b inv body [] ρ Hm arrs_nil Hb Hsc).
  Qed.

End Sim.

(** ** The triples

    The simulation with the hypotheses of a triple, for every valuation
    with non-negative array lengths and every interpretation of the
    unknowns: the formula of algorithm 2 is valid under the hypotheses
    exactly when the formula of algorithm 1 is ([wvalid]).  From
    algorithm 2 to algorithm 1 the names of algorithm 2 alone take the
    values the valuation of algorithm 1 already gives them (β is that
    valuation); in the body of a loop [gh.y] takes the value of
    [old.y]. *)

(** [gh.y] with the value of [old.y]. *)
Definition gh_fill (ρ : valuation) : valuation :=
  mkVal (fun x => match classify x with KGh y => vint ρ (old_name y) | _ => vint ρ x end)
        (vbool ρ)
        (fun x => match classify x with KGh y => vlen ρ (old_name y) | _ => vlen ρ x end).

Lemma gh_fill_nonneg : forall ρ, lens_nonneg ρ -> lens_nonneg (gh_fill ρ).
Proof. intros ρ H x. unfold gh_fill. cbn [vlen]. destruct (classify x); apply H. Qed.

Section Triples.
  Variable Δ : senv.
  Hypothesis HΔ : delta_ok Δ = true.
  Variable P : prog.
  Variable Sp : hspec.
  Variable procs : list wproc.
  Variable Rs : rtable.

  Lemma entry_hyps_holds : forall ki ρ, Forall (holds ki ρ) (entry_hyps Δ) <->
    (forall y, assoc y Δ = Some TyInt -> vint ρ y = vint ρ (old_name y)) /\
    (forall y, assoc y Δ = Some TyArr -> vlen ρ y = vlen ρ (old_name y)).
  Proof.
    intros ki ρ. unfold entry_hyps. rewrite Forall_map, Forall_forall. split.
    - intros H. split; intros y Hy; apply assoc_some_In in Hy; exact (H _ Hy).
    - intros [Hi Ha] [y U] Hin. cbn [fst snd]. pose proof (delta_assoc Δ HΔ y U Hin) as Hy.
      destruct (delta_ty Δ HΔ y U Hy) as [-> | ->]; [exact (Hi y Hy) | exact (Ha y Hy)].
  Qed.

  (** A valuation is its own view at the start when the hypotheses
      [old.y = y] of its mode hold. *)
  Lemma view_self : forall m ρ,
    (forall y a, assoc y Δ = Some TyInt -> oimg m y = Some a -> aint ρ a = vint ρ (old_name y)) ->
    (forall y a, assoc y Δ = Some TyArr -> oimg m y = Some a -> alen ρ a = vlen ρ (old_name y)) ->
    veq (view ρ Δ m [] ρ) ρ.
  Proof.
    intros m ρ Hi Ha. apply (view_back ρ Δ HΔ m ρ); [intros; split; reflexivity | reflexivity | exact Hi | exact Ha].
  Qed.

  (** The main triple. *)
  Theorem main_agree : forall scope c pre post,
    wcmd_ok Δ VMain P Sp procs Rs c -> Forall (scoped Δ) pre -> scoped Δ post ->
    wvalid pre (windex P Sp Δ scope [] [] (tr Δ Rs false c 0 (fun _ => ERet AUnit)) post)
    <-> wvalid pre (wp procs Δ Rs true scope c (WGoal (LResult scope) post)).
  Proof.
    intros scope c pre post Hok Hpre Hpost.
    assert (Hsim : forall ki β,
              sim ki β Δ VMain (fun ρ => lens_nonneg ρ /\ Forall (holds ki (view β Δ VMain [] ρ)) pre) []
                (windex P Sp Δ scope [] [] (tr Δ Rs false c 0 (fun _ => ERet AUnit)) post)
                (wp procs Δ Rs true scope c (WGoal (LResult scope) post))).
    { intros ki β.
      apply (triple_sim ki β Δ HΔ VMain P Sp procs Rs scope c post _ 0 [] [] Hok (inv_start ki β Δ HΔ VMain pre)).
      intros μ' ρ Harr. exact (ret_main ki β Δ HΔ VMain post μ' ρ Hpost Harr). }
    assert (Hpre' : forall ki β ρ, Forall (holds ki (view β Δ VMain [] ρ)) pre <-> Forall (holds ki ρ) pre).
    { intros ki β ρ. apply Forall_iff. intros p Hp.
      exact (view_nil_scoped ki β Δ HΔ VMain ρ p (proj1 (Forall_forall _ _) Hpre p Hp)). }
    split; intros H ki ρ Hl Hh; pose proof (Hsim ki ρ) as S0; unfold sim, vall, aall in S0;
      destruct S0 as [S1 S2].
    - assert (V : veq (view ρ Δ VMain [] ρ) ρ).
      { apply view_self; intros y a _ E; cbn [oimg] in E; discriminate E. }
      apply (proj1 (wsem_veq ki _ _ _ V)). apply S1.
      + intros ρ' [Hl' Hh']. apply (H ki ρ' Hl'). apply (Hpre' ki ρ ρ'). exact Hh'.
      + split; [exact Hl | apply (Hpre' ki ρ ρ); exact Hh].
    - apply S2.
      + intros ρ' [Hl' Hh']. apply (H ki (view ρ Δ VMain [] ρ')); [ | exact Hh'].
        apply view_nonneg; assumption.
      + split; [exact Hl | apply (Hpre' ki ρ ρ); exact Hh].
  Qed.

  (** The triple of a procedure: algorithm 1 has the hypotheses
      [x = old.x], algorithm 2 reads [old.x] as the entry name [x]. *)
  Theorem proc_agree : forall scope c pre post,
    wcmd_ok Δ VProc P Sp procs Rs c -> Forall (scoped Δ) pre ->
    scoped ((nu, TyUnit) :: Δ ++ old_ctx Δ) post ->
    wvalid pre (windex P Sp Δ scope [] [] (tr Δ Rs false c 0 (fun _ => ERet AUnit)) post)
    <-> wvalid (pre ++ entry_hyps Δ) (wp procs Δ Rs true scope c (WGoal (LResult scope) post)).
  Proof.
    intros scope c pre post Hok Hpre Hpost.
    assert (Hsim : forall ki β,
              sim ki β Δ VProc (fun ρ => lens_nonneg ρ /\ Forall (holds ki (view β Δ VProc [] ρ)) pre) []
                (windex P Sp Δ scope [] [] (tr Δ Rs false c 0 (fun _ => ERet AUnit)) post)
                (wp procs Δ Rs true scope c (WGoal (LResult scope) post))).
    { intros ki β.
      apply (triple_sim ki β Δ HΔ VProc P Sp procs Rs scope c post _ 0 [] [] Hok (inv_start ki β Δ HΔ VProc pre)).
      intros μ' ρ Harr. exact (ret_proc ki β Δ HΔ VProc post μ' ρ eq_refl Hpost Harr). }
    assert (Hpre' : forall ki β ρ, Forall (holds ki (view β Δ VProc [] ρ)) pre <-> Forall (holds ki ρ) pre).
    { intros ki β ρ. apply Forall_iff. intros p Hp.
      exact (view_nil_scoped ki β Δ HΔ VProc ρ p (proj1 (Forall_forall _ _) Hpre p Hp)). }
    split; intros H ki ρ Hl Hh; pose proof (Hsim ki ρ) as S0; unfold sim, vall, aall in S0;
      destruct S0 as [S1 S2].
    - apply Forall_app in Hh as [Hh He]. apply entry_hyps_holds in He as [Hei Hea].
      assert (V : veq (view ρ Δ VProc [] ρ) ρ).
      { apply view_self; intros y a Hy E; cbn [oimg] in E; injection E as <-; [exact (Hei y Hy) | exact (Hea y Hy)]. }
      apply (proj1 (wsem_veq ki _ _ _ V)). apply S1.
      + intros ρ' [Hl' Hh']. apply (H ki ρ' Hl'). apply (Hpre' ki ρ ρ'). exact Hh'.
      + split; [exact Hl | apply (Hpre' ki ρ ρ); exact Hh].
    - apply S2.
      + intros ρ' [Hl' Hh']. apply (H ki (view ρ Δ VProc [] ρ')); [apply view_nonneg; assumption | ].
        apply Forall_app. split; [exact Hh' | ]. apply entry_hyps_holds. split; intros y Hy.
        * rewrite (view_int ρ Δ VProc [] ρ' y Hy), (view_old_int ρ Δ HΔ VProc [] ρ' y (AVar y) Hy eq_refl).
          reflexivity.
        * rewrite (view_arr ρ Δ VProc [] ρ' y Hy), (view_old_arr ρ Δ HΔ VProc [] ρ' y (AVar y) Hy eq_refl).
          reflexivity.
      + split; [exact Hl | apply (Hpre' ki ρ ρ); exact Hh].
  Qed.

  (** The body of a loop: algorithm 2 checks the body of its procedure
      under I ∧ R with [gh.y] for [old.y], algorithm 1 the body of the
      loop under I ∧ R ∧ b. *)
  Theorem loop_agree : forall r lp b inv body,
    copy_base r = true -> wcond_ok Δ b ->
    loop_fact Δ VLoop P Sp procs Rs (CWhile r lp b inv body) -> wcmd_ok Δ VLoop P Sp procs Rs body ->
    (forall p y, In p (known_R Rs lp) -> In y (wmod procs body) -> ~ In y (fnames p)) ->
    wvalid (hc_pre (loop_contract procs Δ Rs (CWhile r lp b inv body)))
      (windex P Sp Δ lp [] [] (loop_body Δ Rs (CWhile r lp b inv body))
         (hc_post (loop_contract procs Δ Rs (CWhile r lp b inv body))))
    <-> wvalid (inv :: known_R Rs lp ++ [wcond_formula b])
          (wp procs Δ Rs true lp body (WGoal (LResult lp) inv)).
  Proof.
    intros r lp b inv body Hr Hb Hf Hbody HK2. pose proof Hf as [_ Hsc].
    set (c := CWhile r lp b inv body) in *.
    set (w1 := WAnd (WImp (wcond_formula b) (wp procs Δ Rs true lp body (WGoal (LResult lp) inv)))
                    (WImp (FNot (wcond_formula b))
                       (WGoal (LResult lp) (fand inv (FNot (wcond_formula b)))))).
    assert (Hsim : forall ki β,
              sim ki β Δ VLoop
                (fun ρ => lens_nonneg ρ /\ Forall (holds ki (view β Δ VLoop [] ρ)) (inv :: known_R Rs lp)) []
                (windex P Sp Δ lp [] [] (loop_body Δ Rs c) (hc_post (loop_contract procs Δ Rs c))) w1).
    { intros ki β.
      apply (loop_body_sim ki β Δ HΔ VLoop P Sp procs Rs lp r lp b inv body _ (LResult lp) (LResult lp)
               eq_refl Hr Hb Hf Hbody HK2 (inv_start ki β Δ HΔ VLoop (inv :: known_R Rs lp))).
      intros ρ [_ Hh]. exact (Forall_inv_tail Hh). }
    assert (Hhyp : forall ki β ρ,
              Forall (holds ki ρ) (hc_pre (loop_contract procs Δ Rs c))
              <-> Forall (holds ki (view β Δ VLoop [] ρ)) (inv :: known_R Rs lp)).
    { intros ki β ρ. unfold c. cbn [loop_contract hc_pre]. rewrite Forall_map. apply Forall_iff.
      intros p Hp. cbv beta.
      apply (loop_hyp_view ki β Δ HΔ VLoop Rs (CWhile r lp b inv body) ρ p eq_refl).
      - exact (proj1 (Forall_forall _ _) Hsc p Hp).
      - intros y Hy. apply (uses_old_in _ p y); [ | exact Hy]. cbn [loop_facts].
        destruct Hp as [<- | Hp]; [now left | right; apply in_or_app; now left]. }
    split; intros H ki ρ Hl Hh.
    - pose proof (Hsim ki ρ) as S0. unfold sim, vall, aall in S0. destruct S0 as [S1 _].
      apply Forall_cons_iff in Hh as [Hinv Hh]. apply Forall_app in Hh as [HR Hbf].
      assert (V : veq (view ρ Δ VLoop [] (gh_fill ρ)) ρ).
      { apply (view_back ρ Δ HΔ VLoop (gh_fill ρ)).
        - intros x Hx. unfold gh_fill. cbn [vint vlen].
          destruct (classify x) eqn:E; try (split; reflexivity).
          first [elim (Hx _ E) | elim (Hx _ eq_refl)].
        - reflexivity.
        - intros y a Hy E. cbn [oimg] in E. injection E as <-. unfold aint, gh_fill. cbn [aterm teval vint].
          rewrite (classify_gh y (proj2 (delta_var Δ HΔ y _ Hy))). reflexivity.
        - intros y a Hy E. cbn [oimg] in E. injection E as <-. unfold gh_fill. cbn [alen vlen].
          rewrite (classify_gh y (proj2 (delta_var Δ HΔ y _ Hy))). reflexivity. }
      assert (G : wsem ki (view ρ Δ VLoop [] (gh_fill ρ)) w1).
      { apply S1.
        - intros ρ' [Hl' Hh']. apply (H ki ρ' Hl'). apply (Hhyp ki ρ ρ'). exact Hh'.
        - split; [apply gh_fill_nonneg, Hl | ].
          apply (Forall_impl _ (fun p Hp => proj2 (holds_veq ki _ _ p V) Hp)).
          constructor; assumption. }
      apply (proj1 (wsem_veq ki _ _ _ V)) in G. unfold w1 in G. cbn [wsem] in G. destruct G as [G _].
      apply G. exact (Forall_inv Hbf).
    - pose proof (Hsim ki ρ) as S0. unfold sim, vall, aall in S0. destruct S0 as [_ S2].
      apply S2.
      + intros ρ' [Hl' Hh']. unfold w1. cbn [wsem]. split.
        * intros Hbf. apply (H ki (view ρ Δ VLoop [] ρ')); [apply view_nonneg; assumption | ].
          apply Forall_cons_iff in Hh' as [Hinv HR]. constructor; [exact Hinv | ].
          apply Forall_app. split; [exact HR | constructor; [exact Hbf | constructor]].
        * intros Hnb. apply holds_fand_not. split; [exact (Forall_inv Hh') | exact Hnb].
      + split; [exact Hl | apply (Hhyp ki ρ ρ); exact Hh].
  Qed.
End Triples.
