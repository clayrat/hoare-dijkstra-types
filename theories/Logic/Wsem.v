(** * The meaning of the formulas of wp

    [flatten] of lecture 9 turns a nested formula [wpf] into flat
    obligations; [wsem] reads the same formula in one valuation: a goal
    holds, a conjunction is a conjunction, [p ⇒ w] an implication, and a
    node [WAll x] is passed, as [flatten] passes it.  In one valuation
    [WAll x] is not a quantifier: the formula under it is read at the
    value the valuation gives [x].  The names of an obligation are
    quantified at the top, by its validity.

    - [flatten_sem]: the obligations of [flatten H w] are all valid
      exactly when [w] holds in every valuation with non-negative lengths
      that satisfies [H].  Both algorithms are [flatten] of a formula
      ([wp] of Vc/Wp.v; the index of a body, [gen_flatten] of
      HoareTy/Index.v), so their agreement (Vc/Sim.v) compares two
      formulas, each over all such valuations of its side, not two
      lists of obligations; in one valuation the two formulas may
      differ;
    - [wsem_lens]: a formula has one meaning in two valuations with the
      same integers and booleans and the same lengths at the names
      under [len] in it ([wlens] of Logic/Wpf.v);
    - [veq]: two valuations equal at every name; without extensionality
      it stands for their equality, and [holds] and [wsem] respect it
      ([wsem_veq], a case of [wsem_lens]);
    - [vset_int], [vset_len]: a valuation with one integer or one length
      changed;
    - [wsem] under the operations of Logic/Wpf.v: a substitution is a
      change of the valuation ([wsem_wsubst], by [holds_subst] of
      lecture 9), a term put for [len a] is the change of that length
      ([wsem_node], by [holds_len_node]), the binders [walls] change
      nothing.

    The module depends on lecture 9 only. *)

From Stdlib Require Import String List Bool ZArith.
Import ListNotations.
From Liquid.Common Require Import Assoc.
From Liquid.Logic Require Import Formula Subst Obligation.
From Liquid.Refine Require Import Spec(extend).
From Liquid.Refine Require Import Wp(wpf(..), flatten).
From Liquid.Solver Require Import Diff(node(..), node_eqb, node_eqb_refl, node_eqb_false).
From Liquid.Solver Require Import Elim(tsubst_node, asubst_node, fsubst_node).
From Hoare.Logic Require Import Valid Wpf.

Local Open Scope list_scope.

Fixpoint wsem (ki : kinterp) (ρ : valuation) (w : wpf) : Prop :=
  match w with
  | WGoal _ g => holds ki ρ g
  | WAnd w1 w2 => wsem ki ρ w1 /\ wsem ki ρ w2
  | WImp h w' => holds ki ρ h -> wsem ki ρ w'
  | WAll _ w' => wsem ki ρ w'
  end.

(** [w] holds in every valuation with non-negative array lengths that
    satisfies the hypotheses [H]. *)
Definition wvalid (H : list formula) (w : wpf) : Prop :=
  forall ki ρ, lens_nonneg ρ -> Forall (holds ki ρ) H -> wsem ki ρ w.

(** ** Hypotheses *)

Lemma extend_holds : forall ki ρ H h,
  Forall (holds ki ρ) (extend H h) <-> Forall (holds ki ρ) H /\ holds ki ρ h.
Proof.
  intros ki ρ H h. unfold extend. destruct (is_ftrue h) eqn:E.
  - split; [intros A; split; [exact A | exact (is_ftrue_holds ki ρ h E)] | tauto].
  - rewrite Forall_app. split; intros [A B]; (split; [exact A | ]).
    + now inversion B.
    + constructor; [exact B | constructor].
Qed.

Lemma fold_extend_holds : forall ki ρ φ H,
  Forall (holds ki ρ) (fold_left extend φ H) <-> Forall (holds ki ρ) H /\ Forall (holds ki ρ) φ.
Proof.
  intros ki ρ φ. induction φ as [|p φ IH]; intros H; cbn [fold_left].
  - split; [intros A; split; [exact A | constructor] | tauto].
  - rewrite IH, extend_holds, Forall_cons_iff. tauto.
Qed.

(** ** The obligations of a formula *)

Theorem flatten_sem : forall w H, all_valid (flatten H w) <-> wvalid H w.
Proof.
  induction w as [l g | w1 IH1 w2 IH2 | h w IH | x w IH]; intros H; cbn [flatten].
  - rewrite all_valid_emit. reflexivity.
  - rewrite all_valid_app, IH1, IH2. unfold wvalid. cbn [wsem]. split.
    + intros [A B] ki ρ Hl Hh. split; auto.
    + intros A. split; intros ki ρ Hl Hh; apply (A ki ρ Hl Hh).
  - rewrite IH. unfold wvalid. cbn [wsem]. split; intros A ki ρ Hl Hh.
    + intros Hh'. apply A; [exact Hl | ]. apply extend_holds. auto.
    + apply extend_holds in Hh as [Hh Hh']. exact (A ki ρ Hl Hh Hh').
  - apply IH.
Qed.

(** ** Two valuations with the same lengths under [len] *)

Lemma wsem_lens : forall ki ρ1 ρ2 w,
  (forall x, vint ρ1 x = vint ρ2 x) -> (forall x, vbool ρ1 x = vbool ρ2 x) ->
  (forall a, In a (wlens w) -> vlen ρ1 a = vlen ρ2 a) -> wsem ki ρ1 w <-> wsem ki ρ2 w.
Proof.
  intros ki ρ1 ρ2 w Hi Hb. induction w as [l g | w1 IH1 w2 IH2 | h w IH | x w IH]; cbn [wlens wsem]; intros Hl.
  - apply holds_agree. split; [intros; apply Hi | split; [intros; apply Hb | exact Hl]].
  - assert (A1 : wsem ki ρ1 w1 <-> wsem ki ρ2 w1) by (apply IH1; intros a Ha; apply Hl, in_or_app; now left).
    assert (A2 : wsem ki ρ1 w2 <-> wsem ki ρ2 w2) by (apply IH2; intros a Ha; apply Hl, in_or_app; now right).
    tauto.
  - assert (A1 : holds ki ρ1 h <-> holds ki ρ2 h).
    { apply holds_agree. split; [intros; apply Hi | split; [intros; apply Hb | ]].
      intros a Ha. apply Hl, in_or_app. now left. }
    assert (A2 : wsem ki ρ1 w <-> wsem ki ρ2 w) by (apply IH; intros a Ha; apply Hl, in_or_app; now right).
    tauto.
  - exact (IH Hl).
Qed.

(** ** Valuations equal at every name *)

Definition veq (ρ1 ρ2 : valuation) : Prop :=
  (forall x, vint ρ1 x = vint ρ2 x) /\ (forall x, vbool ρ1 x = vbool ρ2 x) /\
  (forall x, vlen ρ1 x = vlen ρ2 x).

Lemma veq_refl : forall ρ, veq ρ ρ.
Proof. intros ρ. repeat split. Qed.

Lemma veq_sym : forall ρ1 ρ2, veq ρ1 ρ2 -> veq ρ2 ρ1.
Proof. intros ρ1 ρ2 (A & B & C). repeat split; intros x; symmetry; auto. Qed.

Lemma veq_trans : forall ρ1 ρ2 ρ3, veq ρ1 ρ2 -> veq ρ2 ρ3 -> veq ρ1 ρ3.
Proof.
  intros ρ1 ρ2 ρ3 (A & B & C) (A' & B' & C').
  repeat split; intros x; [rewrite A | rewrite B | rewrite C]; auto.
Qed.

Lemma veq_nonneg : forall ρ1 ρ2, veq ρ1 ρ2 -> lens_nonneg ρ1 -> lens_nonneg ρ2.
Proof. intros ρ1 ρ2 (_ & _ & C) H a. rewrite <- C. apply H. Qed.

Lemma teval_veq : forall ρ1 ρ2 t, veq ρ1 ρ2 -> teval ρ1 t = teval ρ2 t.
Proof. intros ρ1 ρ2 t (A & _ & C). apply teval_agree; intros; auto. Qed.

Lemma holds_veq : forall ki ρ1 ρ2 p, veq ρ1 ρ2 -> holds ki ρ1 p <-> holds ki ρ2 p.
Proof. intros ki ρ1 ρ2 p (A & B & C). apply holds_agree. repeat split; intros; auto. Qed.

Lemma wsem_veq : forall ki ρ1 ρ2 w, veq ρ1 ρ2 -> wsem ki ρ1 w <-> wsem ki ρ2 w.
Proof. intros ki ρ1 ρ2 w (A & B & C). apply wsem_lens; [exact A | exact B | intros a _; apply C]. Qed.

Lemma subst_val_veq : forall s ρ1 ρ2, veq ρ1 ρ2 -> veq (subst_val s ρ1) (subst_val s ρ2).
Proof.
  intros s ρ1 ρ2 E. pose proof E as (A & B & C). repeat split; intros x; cbn.
  - destruct (assoc x (s_int s)); [apply teval_veq, E | apply A].
  - destruct (assoc x (s_bool s)) as [[y | c] | ]; cbn; auto.
  - apply C.
Qed.

(** ** One value changed *)

Definition vset_int (ρ : valuation) (x : string) (z : Z) : valuation :=
  mkVal (fun y => if String.eqb y x then z else vint ρ y) (vbool ρ) (vlen ρ).

Definition vset_len (ρ : valuation) (a : string) (z : Z) : valuation :=
  mkVal (vint ρ) (vbool ρ) (fun b => if String.eqb b a then z else vlen ρ b).

Lemma vset_int_nonneg : forall ρ x z, lens_nonneg ρ -> lens_nonneg (vset_int ρ x z).
Proof. intros ρ x z H a. exact (H a). Qed.

Lemma vset_len_nonneg : forall ρ a z, lens_nonneg ρ -> (0 <= z)%Z -> lens_nonneg (vset_len ρ a z).
Proof. intros ρ a z H Hz b. cbn. destruct (String.eqb b a); auto. Qed.

Lemma vset_int_at : forall ρ x z, vint (vset_int ρ x z) x = z.
Proof. intros ρ x z. unfold vset_int. cbn [vint]. now rewrite String.eqb_refl. Qed.

Lemma vset_int_other : forall ρ x z y, y <> x -> vint (vset_int ρ x z) y = vint ρ y.
Proof. intros ρ x z y Hne. unfold vset_int. cbn [vint]. destruct (String.eqb_spec y x); [contradiction | reflexivity]. Qed.

Lemma vset_len_at : forall ρ x z, vlen (vset_len ρ x z) x = z.
Proof. intros ρ x z. unfold vset_len. cbn [vlen]. now rewrite String.eqb_refl. Qed.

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

(** ** The operations of Logic/Wpf.v *)

(** A map of the formulas that is a change of the valuation. *)
Lemma wsem_wmap : forall ki f ρ ρ' w,
  (forall p, holds ki ρ (f p) <-> holds ki ρ' p) -> wsem ki ρ (wmap f w) <-> wsem ki ρ' w.
Proof.
  intros ki f ρ ρ' w Hf. induction w as [l g | w1 IH1 w2 IH2 | h w IH | x w IH]; cbn [wmap wsem].
  - apply Hf.
  - now rewrite IH1, IH2.
  - now rewrite IH, Hf.
  - exact IH.
Qed.

Lemma wsem_wsubst : forall ki s ρ w, wsem ki ρ (wsubst s w) <-> wsem ki (subst_val s ρ) w.
Proof. intros ki s ρ w. apply wsem_wmap. intros p. apply holds_subst. Qed.

Lemma wsem_node : forall ki ρ a s w,
  wsem ki ρ (wsubst_node (NLen a) s w) <-> wsem ki (vset_len ρ a (teval ρ s)) w.
Proof. intros ki ρ a s w. apply wsem_wmap. intros p. apply holds_len_node. Qed.

Lemma wsem_walls : forall ki ρ xs w, wsem ki ρ (walls xs w) <-> wsem ki ρ w.
Proof. intros ki ρ xs w. induction xs as [|x xs IH]; cbn [walls wsem]; [reflexivity | exact IH]. Qed.
