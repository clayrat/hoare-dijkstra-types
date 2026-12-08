(** * The heap variant: the valuations of a state

    The obligations of the heap variant are the flattening of [hwp]
    (Heap/Check.v), so by [flatten_sem] they are valid exactly when
    [hwp] holds in every valuation with non-negative array lengths that
    satisfies the precondition.  This module says which of these
    valuations stand for a state of the evaluator, for a fixed triple
    [H].  The guarantee (Heap/Sound.v) runs on them.

    - [agree s ρ]: every declared name has in [s] the integer ρ gives
      it, and the array at the address of an address name [a] has the
      length ρ gives [len a].  Nothing is asked of the other names.
      [hval s] of Heap/Eval.v agrees with an admissible state
      ([agree_hval]), and a state that a valuation agrees with is
      admissible ([agree_hadm]).  Two address names at one address
      have one length ([agree_same_len]).  A formula the checker
      accepts for the triple has in a valuation that agrees with [s]
      the value it has in [hval s] ([agree_holds]).
    - The steps of a command change a state at an integer variable
      ([agree_vars]) or at the array of one address ([agree_heap]).
      [lshift p d ρ] adds [d] to the length of every address name at
      the address [p]: when the array at [p] changes its length by
      [d] and nothing else changes, it agrees with the new state if ρ
      agrees with the old one ([agree_shift]); [pop] is d = −1, and
      d = 1 goes back.
    - The value of a read is not in the logic: [wpTerm] binds it to
      [rd.N], and [wsem] passes the binder, so a formula under it is
      read at the value the valuation gives [rd.N].  [Θ s n h] is the
      set of valuations with non-negative lengths that agree with [s]
      and give [rd.j] the value [h j] for every [j < n].  The numbering
      pass gives the reads of a command increasing numbers in the order
      of the run ([num_term], [num_cmd]), so a read [rd.n] met at
      Θ s n h is not constrained yet; after it the set is
      Θ s (n + 1) h′ with [h′ n] the value read.  The names matter:
      with one name for two reads the formula would take their values
      for equal.  When no declared name is the name of a read ([Hrd]),
      Θ s n h is not empty for an admissible [s] ([Θ_inhabited]:
      [hval s] with the values [h j] at the first [n] names of reads).

    The triple is an implicit argument of the lemmas; [agree],
    [lshift] and [Θ] take it explicitly. *)

From Stdlib Require Import String List Bool ZArith Lia.
Import ListNotations.
From Liquid.Common Require Import Assoc Result.
From Liquid.Logic Require Import Formula Obligation.
From Hoare.Logic Require Import Wsem.
From Hoare.Lang Require Import Names.
From Hoare.Heap Require Import Syntax Typing Eval.

Local Open Scope Z_scope.
Local Open Scope list_scope.

Section Valuation.
  Context {H : htriple}.
  Variable ki : kinterp.

  (** ** A state and its valuations *)

  Definition agree (s : hstate) (ρ : valuation) : Prop :=
    (forall x, In x (hnames H) -> assoc x (hs_vars s) = Some (vint ρ x)) /\
    (forall a, In a (h_addrs H) ->
       exists l, hlookup (vint ρ a) (hs_heap s) = Some l /\ vlen ρ a = zlen l).

  Lemma agree_harr : forall s ρ a, agree s ρ -> In a (h_addrs H) ->
    exists l, harr s a = Ok (vint ρ a, l) /\ vlen ρ a = zlen l.
  Proof.
    intros s ρ a [Hv Ha] Hin. destruct (Ha a Hin) as (l & Hl & Hlen). exists l. split; [ | exact Hlen].
    unfold harr, hvar. rewrite (Hv a (addr_name a Hin)). cbn. now rewrite Hl.
  Qed.

  (** One address, one array. *)
  Lemma agree_same_len : forall s ρ a c, agree s ρ -> In a (h_addrs H) -> In c (h_addrs H) ->
    vint ρ a = vint ρ c -> vlen ρ a = vlen ρ c.
  Proof.
    intros s ρ a c [_ Ha] Hia Hic E. destruct (Ha a Hia) as (l & Hl & ->). destruct (Ha c Hic) as (l' & Hl' & ->).
    rewrite E in Hl. congruence.
  Qed.

  Lemma agree_hval : forall s, hadm H s = true -> agree s (hval s).
  Proof.
    intros s Ha. unfold hadm in Ha. apply andb_prop in Ha as [Hv Har]. rewrite forallb_forall in Hv, Har. split.
    - intros x Hx. specialize (Hv x Hx). cbn [hval vint]. destruct (assoc x (hs_vars s)); [reflexivity | discriminate Hv].
    - intros a Hin. specialize (Har a Hin). cbn [hval vint vlen]. unfold harr, hvar in *.
      destruct (assoc a (hs_vars s)) as [p | ]; cbn in Har |- *; [ | discriminate Har].
      destruct (hlookup p (hs_heap s)) as [l | ]; [ | discriminate Har]. exists l. split; reflexivity.
  Qed.

  Lemma agree_hadm : forall s ρ, agree s ρ -> hadm H s = true.
  Proof.
    intros s ρ Hag. unfold hadm. apply andb_true_intro. split; apply forallb_forall.
    - intros x Hx. now rewrite (proj1 Hag x Hx).
    - intros a Hin. destruct (agree_harr s ρ a Hag Hin) as (l & Hl & _). now rewrite Hl.
  Qed.

  Lemma hval_nonneg : forall s, lens_nonneg (hval s).
  Proof. intros s a. cbn [hval vlen]. destruct (harr s a) as [pl | e]; [unfold zlen; lia | lia]. Qed.

  (** A formula of the triple in a valuation of a state. *)
  Lemma agree_holds : forall s ρ p, agree s ρ -> hformula_ok H p = true ->
    (holds ki ρ p <-> holds ki (hval s) p).
  Proof.
    intros s ρ p Hag Hf. unfold hformula_ok in Hf. apply andb_prop in Hf as [Hf Hb].
    apply andb_prop in Hf as [Hf Hl]. apply andb_prop in Hf as [_ Hv]. rewrite forallb_forall in Hv, Hl.
    apply holds_agree. split; [ | split].
    - intros x Hx. specialize (Hv x Hx). apply memb_In in Hv. cbn [hval vint]. now rewrite (proj1 Hag x Hv).
    - destruct (fbvars p); [intros b [] | discriminate Hb].
    - intros a Ha. specialize (Hl a Ha). unfold is_addr in Hl. apply memb_In in Hl.
      destruct (agree_harr s ρ a Hag Hl) as (l & El & Elen). cbn [hval vlen]. rewrite El. exact Elen.
  Qed.

  (** ** The steps of a command *)

  (** A change of one integer variable. *)
  Lemma agree_vars : forall s1 s2 ρ1 ρ2 x, hs_heap s2 = hs_heap s1 -> ~ In x (h_addrs H) ->
    (forall y, y <> x -> assoc y (hs_vars s2) = assoc y (hs_vars s1)) ->
    assoc x (hs_vars s2) = Some (vint ρ2 x) ->
    (forall y, y <> x -> vint ρ2 y = vint ρ1 y) -> (forall a, vlen ρ2 a = vlen ρ1 a) ->
    agree s1 ρ1 -> agree s2 ρ2.
  Proof.
    intros s1 s2 ρ1 ρ2 x Hh Hx Hvs Hvx Hi Hl [Hv Ha]. split.
    - intros y Hy. destruct (string_dec y x) as [-> | Hne]; [exact Hvx | ].
      now rewrite (Hvs y Hne), (Hi y Hne), (Hv y Hy).
    - intros a Hin. assert (Hne : a <> x) by (intros ->; contradiction).
      rewrite Hh, (Hi a Hne), Hl. exact (Ha a Hin).
  Qed.

  (** A change of the array at one address. *)
  Lemma agree_heap : forall s1 s2 ρ ρ' p l1 l2, hs_vars s2 = hs_vars s1 ->
    hlookup p (hs_heap s1) = Some l1 -> hlookup p (hs_heap s2) = Some l2 ->
    (forall q, q <> p -> hlookup q (hs_heap s2) = hlookup q (hs_heap s1)) ->
    (forall x, vint ρ' x = vint ρ x) ->
    (forall a, In a (h_addrs H) -> vint ρ a = p -> vlen ρ a = zlen l1 -> vlen ρ' a = zlen l2) ->
    (forall a, In a (h_addrs H) -> vint ρ a <> p -> vlen ρ' a = vlen ρ a) ->
    agree s1 ρ -> agree s2 ρ'.
  Proof.
    intros s1 s2 ρ ρ' p l1 l2 Hvs H1 H2 Hq Hi Hat Hoff [Hv Ha]. split.
    - intros x Hx. now rewrite Hvs, Hi, (Hv x Hx).
    - intros a Hin. destruct (Ha a Hin) as (l & Hl & Hlen). rewrite Hi.
      destruct (Z.eq_dec (vint ρ a) p) as [E | Hne].
      + exists l2. rewrite E in Hl |- *. split; [exact H2 | ]. apply (Hat a Hin E). congruence.
      + exists l. rewrite (Hq _ Hne), (Hoff a Hin Hne). split; assumption.
  Qed.

  (** [d] added to the length of every address name at [p]. *)
  Definition lshift (p d : Z) (ρ : valuation) : valuation :=
    mkVal (vint ρ) (vbool ρ)
      (fun a => if memb a (h_addrs H) && (vint ρ a =? p) then vlen ρ a + d else vlen ρ a).

  Lemma agree_shift : forall s1 s2 ρ p l1 l2 d, hs_vars s2 = hs_vars s1 ->
    hlookup p (hs_heap s1) = Some l1 -> hlookup p (hs_heap s2) = Some l2 ->
    (forall q, q <> p -> hlookup q (hs_heap s2) = hlookup q (hs_heap s1)) ->
    zlen l2 = zlen l1 + d -> agree s1 ρ -> agree s2 (lshift p d ρ).
  Proof.
    intros s1 s2 ρ p l1 l2 d Hvs H1 H2 Hq Hd.
    apply (agree_heap s1 s2 ρ (lshift p d ρ) p l1 l2 Hvs H1 H2 Hq (fun _ => eq_refl)).
    - intros a Hin E Hlen. cbn [lshift vlen]. rewrite (proj2 (memb_In _ _) Hin), (proj2 (Z.eqb_eq _ _) E).
      cbn [andb]. lia.
    - intros a Hin Hne. cbn [lshift vlen]. destruct (Z.eqb_spec (vint ρ a) p); [contradiction | ].
      now rewrite andb_false_r.
  Qed.

  (** ** The values of the reads

      The valuations of a state with the values read so far. *)
  Definition Θ (s : hstate) (n : nat) (h : nat -> Z) (ρ : valuation) : Prop :=
    lens_nonneg ρ /\ agree s ρ /\ forall j, (j < n)%nat -> vint ρ (rd_name j) = h j.

  Lemma Θ_mono : forall s n n' h h' ρ, (n <= n')%nat -> (forall j, (j < n)%nat -> h' j = h j) ->
    Θ s n' h' ρ -> Θ s n h ρ.
  Proof.
    intros s n n' h h' ρ Hn Hh (A & B & C). split; [exact A | split; [exact B | ]].
    intros j Hj. rewrite <- (Hh j Hj). apply C. lia.
  Qed.

  (** No declared name is the name of a read. *)
  Hypothesis Hrd : forall n, ~ In (rd_name n) (hnames H).

  Lemma name_not_rd : forall x j, In x (hnames H) -> x <> rd_name j.
  Proof. intros x j Hx ->. exact (Hrd j Hx). Qed.

  (** One more name of a read fixed. *)
  Lemma Θ_rd : forall s n h ρ, Θ s n h ρ -> Θ s (S n) h (vset_int ρ (rd_name n) (h n)).
  Proof.
    intros s n h ρ (A & [Bv Ba] & C). split; [exact (vset_int_nonneg ρ _ _ A) | split; [split | ]].
    - intros x Hx. rewrite (vset_int_other ρ _ _ x (name_not_rd x n Hx)). exact (Bv x Hx).
    - intros a Hin. rewrite (vset_int_other ρ _ _ a (name_not_rd a n (addr_name a Hin))). exact (Ba a Hin).
    - intros j Hj. destruct (Nat.eq_dec j n) as [-> | Hne]; [apply vset_int_at | ].
      rewrite vset_int_other; [apply C; lia | ]. intros E. exact (Hne (rd_name_inj j n E)).
  Qed.

  (** An admissible state has a valuation for any values read: [hval s]
      with [h j] at the first [n] names of reads.  The converse, a
      state with a valuation is admissible, is [agree_hadm]. *)
  Lemma Θ_inhabited : forall s n h, hadm H s = true -> exists ρ, Θ s n h ρ.
  Proof.
    intros s n h Ha. induction n as [|n [ρ Hρ]].
    - exists (hval s). split; [exact (hval_nonneg s) | split; [exact (agree_hval s Ha) | intros j Hj; lia]].
    - exists (vset_int ρ (rd_name n) (h n)). exact (Θ_rd s n h ρ Hρ).
  Qed.
End Valuation.

Arguments agree : clear implicits.
Arguments lshift : clear implicits.
Arguments Θ : clear implicits.
