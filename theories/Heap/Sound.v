(** * The guarantee of algorithm 1 on the heap

    [heap_sound] of Contracts.v: a triple of the heap variant, typed by
    Heap/Typing.v, whose obligations are all valid, runs from every
    admissible state of its precondition without [Stuck], into an
    admissible state of its postcondition ([heap_guarantee]).  There
    are no loops and no calls, so the run ends and the proof is one
    induction on the command ([cmd_sound]), forward along the run.

    The valuations of a state — [agree], and the set Θ s n h of those
    that give the reads made so far their values — are in
    Heap/Valuation.v; the facts of [hwp] — the branches of [pop] in one
    valuation, the names under [len] — in Heap/WpFacts.v.  The lemmas
    here carry the admissibility of the state, not a valuation: the
    goals of a step — the bounds of a read, [0 < len b] of [pop] — say
    something of the state only through a valuation that agrees with
    it, and the step takes one from Θ s n h ([Θ_inhabited]).

    ** The steps

    [term_sound]: let [t] be a typed term, numbered from [n] to [n′],
    [s] an admissible state, and let [wpTerm t K] hold in every
    valuation of Θ s n h.  Then [t] has a value [v] in [s], and for
    some values [h′], equal to [h] below [n], in every valuation of
    Θ s n′ h′ the formula of [t] has the value [v] and [K] of it holds.

    [cmd_sound]: let [c] be a typed command, numbered from [n] to [n′],
    let the names under [len] in [k] be address names ([lensok k]), [s]
    an admissible state, and let [hwp c k] hold in every valuation of
    Θ s n h.  Then the run of [c] from [s] ends in an admissible state
    s′, and for some values [h′], [k] holds in every valuation of
    Θ s′ n′ h′.  The command is the numbered one; the run does not see
    the names of the reads ([heval_num] of Heap/Eval.v).

    - [x := t]: the state changes at [x], and a valuation of the new
      state with the old value at [x] is a valuation of the old one;
      the substitution of the rule is that change ([wsem_wsubst]).
    - [a[i] := t]: the heap changes at one address and the length
      there does not, so the two states have the same valuations.
    - [pop b]: the length at the address p of [b] goes down by one,
      for every address name at p.  From a valuation ρ′ of the new
      state, ρ = [lshift p 1 ρ′] adds one to the length of every
      address name at p and is a valuation of the old state.  In ρ the
      rule of [pop] holds; the addresses in ρ choose one of its 3ᵏ
      branches ([pop_branches_sem]), the hypothesis [len a = len b] of
      a case [a = b] holds because one address has one array, and the
      branch is [k] with [len b − 1] for [len b] and for [len a] of
      every alias chosen: [k] in ρ′ on the names under [len] in [k]
      ([wsem_lens]).

    The last step is where the names under [len] must be address
    names: of another name the states say nothing.  [lensok k] is that
    condition on a continuation; the checker gives it for the
    postcondition and the terms, and [hwp] keeps it ([lensok_hwp] of
    Heap/WpFacts.v). *)

From Stdlib Require Import String List Bool ZArith Lia.
Import ListNotations.
From Liquid.Common Require Import Assoc Result.
From Liquid.Logic Require Import Formula Subst Obligation.
From Liquid.Refine Require Import Wp(wpf(..)).
From Liquid.Refine Require Import Check(client_scope).
From Hoare.Logic Require Import Valid Wpf Wsem.
From Hoare.Lang Require Import Names.
From Hoare.Lang Require Import Store(assoc_update_eq, assoc_update_neq, assoc_update_present).
From Hoare.Lang Require Import Eval(in_bounds_spec, replace_nth, replace_nth_length,
  removelast_length).
From Hoare.While Require Import Syntax Number.
From Hoare.Vc Require Import Term.
From Hoare.Heap Require Import Syntax Typing Eval Wp Check Valuation WpFacts.

Local Open Scope Z_scope.
Local Open Scope list_scope.

Section Sound.
  Variable H : htriple.
  Variable ki : kinterp.
  Variable sc : string.

  (** No declared name is the name of a read. *)
  Hypothesis Hrd : forall n, ~ In (rd_name n) (hnames H).

  (** The valuations of a state and the names under [len], for this
      triple. *)
  Local Notation agree := (agree H).
  Local Notation lshift := (lshift H).
  Local Notation Θ := (Θ H).
  Local Notation lensok := (lensok H).

  (** ** Terms *)

  (** A term without reads has in a state the value of its formula. *)
  Lemma pterm_eval : forall s ρ t, agree s ρ -> pure t = true -> hterm_ok H t = Ok tt ->
    hterm s t = Ok (teval ρ (pterm t)).
  Proof.
    intros s ρ t Hag. induction t as [x | z | t1 IH1 t2 IH2 | t1 IH1 t2 IH2 | a | r a i IH];
      cbn [pure hterm_ok hterm pterm teval]; intros Hp Hok.
    - apply require_ok in Hok. apply memb_In in Hok. unfold hvar. now rewrite (proj1 Hag x Hok).
    - reflexivity.
    - apply andb_prop in Hp as [Hp1 Hp2]. apply bind_tt in Hok as [Ho1 Ho2].
      now rewrite (IH1 Hp1 Ho1), (IH2 Hp2 Ho2).
    - apply andb_prop in Hp as [Hp1 Hp2]. apply bind_tt in Hok as [Ho1 Ho2].
      now rewrite (IH1 Hp1 Ho1), (IH2 Hp2 Ho2).
    - destruct (agree_harr s ρ a Hag (addr_ok_in a Hok)) as (l & Hl & Hlen). rewrite Hl. cbn. now rewrite Hlen.
    - discriminate Hp.
  Qed.

  Lemma cond_eval : forall s ρ b, agree s ρ -> hcond_ok H b = Ok tt ->
    exists bv, hcond s b = Ok bv /\ (holds ki ρ (wcond_formula b) <-> bv = true).
  Proof.
    intros s ρ b Hag Hok. unfold hcond_ok in Hok. apply bind_tt in Hok as [Hp Hok]. apply require_ok in Hp.
    destruct b as [t1 t2 | t1 t2 | t1 t2]; cbn [cond_pure] in Hp; apply andb_prop in Hp as [Hp1 Hp2];
      apply bind_tt in Hok as [Ho1 Ho2]; cbn [hcond wcond_formula holds];
      rewrite (pterm_eval s ρ t1 Hag Hp1 Ho1), (pterm_eval s ρ t2 Hag Hp2 Ho2); cbn [bind];
      eexists; (split; [reflexivity | ]); symmetry.
    - apply Z.ltb_lt.
    - apply Z.leb_le.
    - apply Z.eqb_eq.
  Qed.

  (** A term of a command in an admissible state: its goals give the
      bounds of its reads, the run gives a value, and the continuation
      gets a term of that value in every valuation with the values
      read.  The state is the same before and after. *)
  Lemma term_sound : forall t0 n t n', num_term t0 n = (t, n') -> hterm_ok H t = Ok tt ->
    forall s h K, hadm H s = true -> (forall ρ, Θ s n h ρ -> wsem ki ρ (wpTerm sc t K)) ->
    exists v h', hterm s t = Ok v /\ (forall j, (j < n)%nat -> h' j = h j) /\
      forall ρ, Θ s n' h' ρ -> teval ρ (pterm t) = v /\ wsem ki ρ (K (pterm t)).
  Proof.
    induction t0 as [x | z | t1 IH1 t2 IH2 | t1 IH1 t2 IH2 | a | r0 a i0 IH];
      intros n t n' E Hok s h K Hadm Hall; cbn [num_term] in E; pose proof (agree_hval s Hadm) as Hag0.
    - injection E as <- <-. cbn [hterm_ok] in Hok. apply require_ok in Hok. apply memb_In in Hok.
      exists (vint (hval s) x), h. cbn [hterm wpTerm pterm] in *.
      split; [unfold hvar; now rewrite (proj1 Hag0 x Hok) | split; [reflexivity | ]].
      intros ρ Hρ. split; [ | exact (Hall ρ Hρ)]. cbn [teval].
      pose proof (proj1 (proj1 (proj2 Hρ)) x Hok) as E1. pose proof (proj1 Hag0 x Hok) as E0.
      congruence.
    - injection E as <- <-. exists z, h. cbn [hterm wpTerm pterm] in *.
      split; [reflexivity | split; [reflexivity | ]].
      intros ρ Hρ. split; [reflexivity | exact (Hall ρ Hρ)].
    - destruct (num_term t1 n) as [t1' n1] eqn:E1. destruct (num_term t2 n1) as [t2' n2] eqn:E2.
      injection E as <- <-. cbn [hterm_ok] in Hok. apply bind_tt in Hok as [Ho1 Ho2]. cbn [wpTerm] in Hall.
      destruct (IH1 n t1' n1 E1 Ho1 s h _ Hadm Hall) as (v1 & h1 & Hv1 & Hh1 & Hk1).
      destruct (IH2 n1 t2' n2 E2 Ho2 s h1 _ Hadm (fun ρ Hρ => proj2 (Hk1 ρ Hρ))) as (v2 & h2 & Hv2 & Hh2 & Hk2).
      pose proof (num_term_le _ _ _ _ E1) as L1. pose proof (num_term_le _ _ _ _ E2) as L2.
      exists (v1 + v2), h2. cbn [hterm pterm]. rewrite Hv1, Hv2.
      split; [reflexivity | split].
      + intros j Hj. rewrite Hh2 by lia. apply Hh1, Hj.
      + intros ρ Hρ. destruct (Hk2 ρ Hρ) as [Ev2 Hk]. split; [ | exact Hk].
        cbn [teval]. rewrite Ev2. f_equal. exact (proj1 (Hk1 ρ (Θ_mono s n1 n2 h1 h2 ρ L2 Hh2 Hρ))).
    - destruct (num_term t1 n) as [t1' n1] eqn:E1. destruct (num_term t2 n1) as [t2' n2] eqn:E2.
      injection E as <- <-. cbn [hterm_ok] in Hok. apply bind_tt in Hok as [Ho1 Ho2]. cbn [wpTerm] in Hall.
      destruct (IH1 n t1' n1 E1 Ho1 s h _ Hadm Hall) as (v1 & h1 & Hv1 & Hh1 & Hk1).
      destruct (IH2 n1 t2' n2 E2 Ho2 s h1 _ Hadm (fun ρ Hρ => proj2 (Hk1 ρ Hρ))) as (v2 & h2 & Hv2 & Hh2 & Hk2).
      pose proof (num_term_le _ _ _ _ E1) as L1. pose proof (num_term_le _ _ _ _ E2) as L2.
      exists (v1 - v2), h2. cbn [hterm pterm]. rewrite Hv1, Hv2.
      split; [reflexivity | split].
      + intros j Hj. rewrite Hh2 by lia. apply Hh1, Hj.
      + intros ρ Hρ. destruct (Hk2 ρ Hρ) as [Ev2 Hk]. split; [ | exact Hk].
        cbn [teval]. rewrite Ev2. f_equal. exact (proj1 (Hk1 ρ (Θ_mono s n1 n2 h1 h2 ρ L2 Hh2 Hρ))).
    - injection E as <- <-. cbn [hterm_ok] in Hok. pose proof (addr_ok_in a Hok) as Hin.
      destruct (agree_harr s (hval s) a Hag0 Hin) as (l & Hl & Hlen).
      exists (zlen l), h. cbn [hterm wpTerm pterm] in *. rewrite Hl.
      split; [reflexivity | split; [reflexivity | ]].
      intros ρ Hρ. split; [ | exact (Hall ρ Hρ)]. cbn [teval].
      destruct (agree_harr s ρ a (proj1 (proj2 Hρ)) Hin) as (l' & Hl' & Hlen').
      rewrite Hl in Hl'. assert (l' = l) as -> by congruence. exact Hlen'.
    - destruct (num_term i0 n) as [i n1] eqn:Ei. injection E as <- <-.
      cbn [hterm_ok] in Hok. apply bind_tt in Hok as [Hoa Hoi]. pose proof (addr_ok_in a Hoa) as Hin.
      cbn [wpTerm] in Hall.
      destruct (IH n i n1 Ei Hoi s h _ Hadm Hall) as (vi & h1 & Hvi & Hh1 & Hk1).
      pose proof (num_term_le _ _ _ _ Ei) as L1.
      destruct (Θ_inhabited Hrd s n1 h1 Hadm) as (ρ1 & Hρ1).
      destruct (agree_harr s ρ1 a (proj1 (proj2 Hρ1)) Hin) as (l & Hl & Hlen).
      destruct (Hk1 ρ1 Hρ1) as [Evi [Hb _]].
      cbn [wsem bounds holds teval] in Hb. rewrite Evi, Hlen in Hb.
      pose proof (proj2 (in_bounds_spec l vi) Hb) as Hin_b.
      exists (nth (Z.to_nat vi) l 0), (fun j => if Nat.eqb j n1 then nth (Z.to_nat vi) l 0 else h1 j).
      cbn [hterm pterm]. rewrite Hvi. cbn [bind]. rewrite Hl. cbn [bind snd]. rewrite Hin_b.
      split; [reflexivity | split].
      + intros j Hj. destruct (Nat.eqb_spec j n1); [lia | apply Hh1, Hj].
      + intros ρ Hρ. split.
        * cbn [teval]. rewrite (proj2 (proj2 Hρ) n1) by lia. now rewrite Nat.eqb_refl.
        * assert (HΘ : Θ s n1 h1 ρ).
          { refine (Θ_mono s n1 (S n1) h1 _ ρ _ _ Hρ); [lia | ].
            intros j Hj. destruct (Nat.eqb_spec j n1); [lia | reflexivity]. }
          destruct (Hk1 ρ HΘ) as [_ [_ Hk]]. exact Hk.
  Qed.

  (** ** Commands *)

  Lemma cmd_sound : forall c0 cnt c cnt', num_cmd c0 cnt = (c, cnt') -> hcmd_ok H c = Ok tt ->
    forall s h k, lensok k -> hadm H s = true ->
      (forall ρ, Θ s (n_rd cnt) h ρ -> wsem ki ρ (hwp sc c k)) ->
      exists s' h', heval c s = Ok s' /\ hadm H s' = true /\
        forall ρ, Θ s' (n_rd cnt') h' ρ -> wsem ki ρ k.
  Proof.
    induction c0 as [ | x t0 | a i0 t0 | b | c1 IH1 c2 IH2 | b0 c1 IH1 c2 IH2 | r lp b0 inv body IH | r p];
      intros cnt c cnt' E Hok s h k Hk Hadm Hall; cbn [num_cmd] in E.
    - (* skip *)
      injection E as <- <-. exists s, h. cbn [heval hwp] in *. split; [reflexivity | split; [exact Hadm | exact Hall]].
    - (* x := t *)
      destruct (num_term t0 (n_rd cnt)) as [t n1] eqn:Et. injection E as <- <-.
      cbn [hcmd_ok] in Hok. apply bind_tt in Hok as [Hna Hok]. apply bind_tt in Hok as [Hv Hot].
      apply require_ok in Hna, Hv. unfold is_var in Hv. apply memb_In in Hv.
      assert (Hx : In x (hnames H)) by (unfold hnames; apply in_or_app; now left).
      assert (Hxa : ~ In x (h_addrs H)).
      { intros F. apply memb_In in F. unfold is_addr in Hna. rewrite F in Hna. discriminate Hna. }
      cbn [hwp] in Hall.
      destruct (term_sound t0 _ t n1 Et Hot s h _ Hadm Hall) as (v & h1 & Hv1 & Hh1 & Hk1).
      pose proof (agree_hval s Hadm) as Hag0. pose proof (proj1 Hag0 x Hx) as Hx1.
      destruct (assoc_update_present x v (hs_vars s)) as [vs Hvs]; [rewrite Hx1; discriminate | ].
      exists (mkHState vs (hs_heap s)), h1. cbn [heval n_rd with_rd]. rewrite Hv1. cbn [bind]. rewrite Hvs.
      split; [reflexivity | split].
      + apply (agree_hadm _ (vset_int (hval s) x v)).
        apply (agree_vars s (mkHState vs (hs_heap s)) (hval s) (vset_int (hval s) x v) x); try assumption;
          try reflexivity.
        * intros y Hne. exact (assoc_update_neq x v _ _ y Hvs Hne).
        * cbn [hs_vars]. rewrite vset_int_at. exact (assoc_update_eq x v _ _ Hvs).
        * intros y Hne. exact (vset_int_other (hval s) x v y Hne).
      + intros ρ' (A' & B' & C').
        assert (Ex' : vint ρ' x = v).
        { pose proof (proj1 B' x Hx) as E'. cbn [hs_vars] in E'. rewrite (assoc_update_eq x v _ _ Hvs) in E'.
          congruence. }
        assert (HΘ : Θ s n1 h1 (vset_int ρ' x (vint (hval s) x))).
        { split; [exact (vset_int_nonneg ρ' x _ A') | split].
          - apply (agree_vars (mkHState vs (hs_heap s)) s ρ' (vset_int ρ' x (vint (hval s) x)) x); try assumption;
              try reflexivity.
            + intros y Hne. symmetry. exact (assoc_update_neq x v _ _ y Hvs Hne).
            + rewrite vset_int_at. exact Hx1.
            + intros y Hne. exact (vset_int_other ρ' x _ y Hne).
          - intros j Hj. rewrite vset_int_other; [exact (C' j Hj) | ].
            intros F. exact (name_not_rd Hrd x j Hx (eq_sym F)). }
        destruct (Hk1 _ HΘ) as [Eu Hsub]. apply wsem_wsubst in Hsub.
        refine (proj1 (wsem_veq ki _ ρ' k _) Hsub). split; [ | split; reflexivity].
        intros y. cbn [subst_val vint add_int subst_empty s_int assoc].
        destruct (String.eqb_spec y x) as [-> | Hne]; [congruence | exact (vset_int_other ρ' x _ y Hne)].
    - (* a[i] := t *)
      destruct (num_term i0 (n_rd cnt)) as [i n1] eqn:Ei. destruct (num_term t0 n1) as [t n2] eqn:Et.
      injection E as <- <-. cbn [hcmd_ok] in Hok. apply bind_tt in Hok as [Hoa Hok].
      apply bind_tt in Hok as [Hoi Hot]. pose proof (addr_ok_in a Hoa) as Hin. cbn [hwp] in Hall.
      destruct (term_sound i0 _ i n1 Ei Hoi s h _ Hadm Hall) as (vi & h1 & Hvi & Hh1 & Hk1).
      destruct (term_sound t0 _ t n2 Et Hot s h1 _ Hadm (fun ρ Hρ => proj2 (Hk1 ρ Hρ)))
        as (v & h2 & Hvt & Hh2 & Hk2).
      pose proof (num_term_le _ _ _ _ Et) as L2.
      destruct (Θ_inhabited Hrd s n2 h2 Hadm) as (ρ2 & HΘ2). pose proof (proj1 (proj2 HΘ2)) as Hag2.
      destruct (agree_harr s ρ2 a Hag2 Hin) as (l & Hl & Hlen).
      pose proof (proj1 (Hk1 ρ2 (Θ_mono s n1 n2 h1 h2 ρ2 L2 Hh2 HΘ2))) as Evi.
      destruct (Hk2 ρ2 HΘ2) as [_ [Hb _]]. cbn [wsem bounds holds teval] in Hb. rewrite Evi, Hlen in Hb.
      pose proof (proj2 (in_bounds_spec l vi) Hb) as Hin_b.
      set (l' := replace_nth l (Z.to_nat vi) v).
      assert (Hlen' : zlen l' = zlen l) by (unfold zlen, l'; now rewrite replace_nth_length).
      assert (Hp : hlookup (vint ρ2 a) (hs_heap s) = Some l).
      { unfold harr, hvar in Hl. rewrite (proj1 Hag2 a (addr_name a Hin)) in Hl. cbn in Hl.
        destruct (hlookup (vint ρ2 a) (hs_heap s)); congruence. }
      exists (set_heap s (vint ρ2 a) l'), h2. cbn [heval n_rd with_rd]. rewrite Hvi, Hvt. cbn [bind]. rewrite Hl.
      cbn [bind]. rewrite Hin_b.
      assert (Hto : forall ρ, agree s ρ -> agree (set_heap s (vint ρ2 a) l') ρ).
      { intros ρ. apply (agree_heap s (set_heap s (vint ρ2 a) l') ρ ρ (vint ρ2 a) l l'); auto.
        - exact (hlookup_set_at s _ l l' Hp).
        - intros q Hq. exact (hlookup_set_other s _ l' q Hq).
        - intros c _ _ Hc. congruence. }
      assert (Hfrom : forall ρ, agree (set_heap s (vint ρ2 a) l') ρ -> agree s ρ).
      { intros ρ. apply (agree_heap (set_heap s (vint ρ2 a) l') s ρ ρ (vint ρ2 a) l' l); auto.
        - exact (hlookup_set_at s _ l l' Hp).
        - intros q Hq. symmetry. exact (hlookup_set_other s _ l' q Hq).
        - intros c _ _ Hc. congruence. }
      split; [reflexivity | split].
      + exact (agree_hadm _ ρ2 (Hto ρ2 Hag2)).
      + intros ρ (A & B & C). destruct (Hk2 ρ (conj A (conj (Hfrom ρ B) C))) as [_ [_ Hk']]. exact Hk'.
    - (* pop b *)
      injection E as <- <-. cbn [hcmd_ok] in Hok. pose proof (addr_ok_in b Hok) as Hb.
      cbn [hwp] in Hall. unfold pop_rule in Hall.
      destruct (Θ_inhabited Hrd s (n_rd cnt) h Hadm) as (ρ0 & Hρ0). pose proof (proj1 (proj2 Hρ0)) as Hag0.
      destruct (agree_harr s ρ0 b Hag0 Hb) as (l & Hl & Hlen).
      destruct (Hall ρ0 Hρ0) as [Hpos _]. cbn [wsem holds teval] in Hpos. rewrite Hlen in Hpos.
      assert (Hne : l <> []) by (intros ->; cbn in Hpos; lia).
      set (p := vint ρ0 b) in *. set (l' := removelast l).
      assert (Hlen' : zlen l' = zlen l + -1).
      { unfold zlen, l'. rewrite (removelast_length l Hne). destruct l; [contradiction | cbn [length]; lia]. }
      assert (Hp : hlookup p (hs_heap s) = Some l).
      { unfold harr, hvar in Hl. rewrite (proj1 (proj1 (proj2 Hρ0)) b (addr_name b Hb)) in Hl. cbn in Hl.
        fold p in Hl. destruct (hlookup p (hs_heap s)); congruence. }
      exists (set_heap s p l'), h. cbn [heval]. rewrite Hl. cbn [bind].
      split; [destruct l; [contradiction | reflexivity] | split].
      + apply (agree_hadm _ (lshift p (-1) ρ0)).
        apply (agree_shift s (set_heap s p l') ρ0 p l l' (-1)); auto.
        * exact (hlookup_set_at s p l l' Hp).
        * intros q Hq. exact (hlookup_set_other s p l' q Hq).
      + intros ρ' (A' & B' & C').
        assert (Ebp : vint ρ' b = p).
        { pose proof (proj1 B' b (addr_name b Hb)) as E1. cbn [set_heap hs_vars] in E1.
          pose proof (proj1 (proj1 (proj2 Hρ0)) b (addr_name b Hb)) as E0. unfold p. congruence. }
        assert (B : agree s (lshift p 1 ρ')).
        { apply (agree_shift (set_heap s p l') s ρ' p l' l 1); auto.
          - exact (hlookup_set_at s p l l' Hp).
          - intros q Hq. symmetry. exact (hlookup_set_other s p l' q Hq).
          - lia. }
        assert (HΘ : Θ s (n_rd cnt) h (lshift p 1 ρ')).
        { split; [ | split; [exact B | exact C']]. intros c. cbn [lshift vlen]. specialize (A' c).
          destruct (memb c (h_addrs H) && (vint ρ' c =? p)); lia. }
        destruct (Hall _ HΘ) as [_ Hbr].
        apply (pop_branches_sem ki b (aliases b k)) in Hbr.
        * apply wsem_node in Hbr. refine (proj1 (wsem_lens ki _ ρ' k _ _ _) Hbr); try reflexivity.
          intros c Hc. pose proof (Hk c Hc) as Hca.
          assert (Hmb : memb b (aliases b k) = false).
          { destruct (memb b (aliases b k)) eqn:Em; [ | reflexivity].
            apply memb_In, aliases_spec in Em. destruct (proj2 Em eq_refl). }
          cbn [vset_len shortv lshift vlen vint teval shortened]. rewrite Hmb. cbn [andb].
          rewrite (proj2 (memb_In _ _) Hb), Ebp, Z.eqb_refl. cbn [andb].
          rewrite (proj2 (memb_In _ _) Hca). cbn [andb].
          destruct (String.eqb_spec c b) as [-> | Hcb]; [lia | ].
          assert (Hal : memb c (aliases b k) = true) by (apply memb_In, aliases_spec; split; assumption).
          rewrite Hal. cbn [andb].
          destruct (Z.eqb_spec (vint ρ' c) p) as [Ec | _]; [ | reflexivity].
          rewrite (agree_same_len (set_heap s p l') ρ' c b B' Hca Hb ltac:(congruence)). lia.
        * intros F. exact (proj2 (proj1 (aliases_spec b k b) F) eq_refl).
        * intros c Hc Ecb. apply (agree_same_len s (lshift p 1 ρ') c b B (Hk c (proj1 (proj1 (aliases_spec b k c) Hc))) Hb Ecb).
    - (* c1; c2 *)
      destruct (num_cmd c1 cnt) as [c1' k1] eqn:E1. destruct (num_cmd c2 k1) as [c2' k2] eqn:E2.
      injection E as <- <-. cbn [hcmd_ok] in Hok. apply bind_tt in Hok as [Ho1 Ho2]. cbn [hwp heval] in *.
      destruct (IH1 cnt c1' k1 E1 Ho1 s h _ (lensok_hwp sc c2' k Ho2 Hk) Hadm Hall) as (s1 & h1 & He1 & Hadm1 & Hall1).
      destruct (IH2 k1 c2' k2 E2 Ho2 s1 h1 k Hk Hadm1 Hall1) as (s2 & h2 & He2 & Hadm2 & Hall2).
      exists s2, h2. rewrite He1. cbn [bind]. split; [exact He2 | split; [exact Hadm2 | exact Hall2]].
    - (* if *)
      destruct (num_cond b0 (n_rd cnt)) as [b n] eqn:Eb. destruct (num_cmd c1 (with_rd cnt n)) as [c1' k1] eqn:E1.
      destruct (num_cmd c2 k1) as [c2' k2] eqn:E2. injection E as <- <-.
      cbn [hcmd_ok] in Hok. apply bind_tt in Hok as [Hob Hok]. apply bind_tt in Hok as [Ho1 Ho2].
      pose proof (num_cond_le _ _ _ _ Eb) as Lb. pose proof (num_cmd_le _ _ _ _ E1) as L1.
      pose proof (num_cmd_le _ _ _ _ E2) as L2. cbn [n_rd with_rd] in L1.
      destruct (cond_eval s (hval s) b (agree_hval s Hadm) Hob) as (bv & Hbv & _).
      assert (Hcond : forall ρ, agree s ρ -> (holds ki ρ (wcond_formula b) <-> bv = true)).
      { intros ρ Hag. destruct (cond_eval s ρ b Hag Hob) as (bv' & Hbv' & Hiff). congruence. }
      cbn [hwp] in Hall. cbn [heval]. rewrite Hbv. cbn [bind].
      destruct bv.
      + destruct (IH1 (with_rd cnt n) c1' k1 E1 Ho1 s h k Hk Hadm) as (s' & h' & He & Hadm' & Hall').
        { intros ρ Hρ. cbn [n_rd with_rd] in Hρ.
          pose proof (Θ_mono s (n_rd cnt) n h h ρ Lb (fun _ _ => eq_refl) Hρ) as Hρ'.
          destruct (Hall ρ Hρ') as [Ht _]. cbn [wsem] in Ht.
          exact (Ht (proj2 (Hcond ρ (proj1 (proj2 Hρ))) eq_refl)). }
        exists s', h'. split; [exact He | split; [exact Hadm' | ]].
        intros ρ Hρ. exact (Hall' ρ (Θ_mono s' (n_rd k1) (n_rd k2) h' h' ρ L2 (fun _ _ => eq_refl) Hρ)).
      + destruct (IH2 k1 c2' k2 E2 Ho2 s h k Hk Hadm) as (s' & h' & He & Hadm' & Hall').
        { intros ρ Hρ.
          pose proof (Θ_mono s (n_rd cnt) (n_rd k1) h h ρ ltac:(lia) (fun _ _ => eq_refl) Hρ) as Hρ'.
          destruct (Hall ρ Hρ') as [_ Hf]. cbn [wsem holds] in Hf. apply Hf.
          intros F. apply (Hcond ρ (proj1 (proj2 Hρ))) in F. discriminate F. }
        exists s', h'. split; [exact He | split; [exact Hadm' | exact Hall']].
    - (* while *)
      cbv zeta in E. destruct (num_cond b0 (n_rd cnt)) as [b' n] eqn:Eb.
      destruct (num_cmd body (mkCnt n (S (n_cl cnt)) (S (n_loop cnt)))) as [body' k1] eqn:E1.
      injection E as <- <-. discriminate Hok.
    - (* call *)
      injection E as <- <-. discriminate Hok.
  Qed.
End Sound.

(** ** The guarantee *)

Theorem heap_guarantee : forall H s, ty_heap (hnumber H) = Ok tt ->
  (forall ob, In ob (heap_obligations (hnumber H)) -> valid ob) ->
  hadm H s = true -> Forall (hsat s) (h_pre H) ->
  exists s', hrun (h_cmd H) s = HDone s' /\ hadm H s' = true /\ hsat s' (h_post H).
Proof.
  intros H s Hty Hval Hadm Hpre.
  unfold hnumber in Hty, Hval. destruct (num_cmd (h_cmd H) (mkCnt 0 0 0)) as [c cnt'] eqn:En.
  set (Hn := mkHTriple (h_vars H) (h_addrs H) (h_pre H) c (h_post H)) in *.
  unfold ty_heap in Hty. apply bind_tt in Hty as [Hnames Hty]. apply bind_tt in Hty as [Hform Hcmd].
  apply require_ok in Hnames, Hform. apply andb_prop in Hnames as [_ Hvars].
  cbn [forallb h_post h_pre Hn] in Hform. apply andb_prop in Hform as [Hpost Hpres].
  rewrite forallb_forall in Hvars, Hpres.
  assert (Hrd : forall n, ~ In (rd_name n) (hnames Hn)).
  { intros n Hin. specialize (Hvars _ Hin). rewrite rd_not_var in Hvars. discriminate Hvars. }
  assert (Hv : all_valid (heap_obligations Hn)) by exact Hval.
  unfold heap_obligations in Hv. apply flatten_sem in Hv. cbn [h_pre h_cmd h_post Hn] in Hv.
  destruct (cmd_sound Hn no_kappa client_scope Hrd (h_cmd H) (mkCnt 0 0 0) c cnt' En Hcmd s
              (fun _ => 0%Z) (WGoal (LResult client_scope) (h_post H)))
    as (s' & h' & He & Hadm' & Hfin).
  - intros a Ha. cbn [wlens] in Ha. unfold hformula_ok in Hpost. apply andb_prop in Hpost as [Hpost _].
    apply andb_prop in Hpost as [_ Hl]. rewrite forallb_forall in Hl. specialize (Hl a Ha).
    unfold is_addr in Hl. now apply memb_In in Hl.
  - exact Hadm.
  - intros ρ (A & B & _). apply (Hv no_kappa ρ A). apply fold_extend_holds. split; [constructor | ].
    apply Forall_forall. intros q Hq. apply (agree_holds no_kappa s ρ q B (Hpres q Hq)).
    exact (proj1 (Forall_forall _ _) Hpre q Hq).
  - exists s'. split; [ | split].
    + unfold hrun. now rewrite <- (heval_num (h_cmd H) (mkCnt 0 0 0) c cnt' s En), He.
    + exact Hadm'.
    + destruct (Θ_inhabited Hrd s' (n_rd cnt') h' Hadm') as (ρ1 & Hρ1).
      unfold hsat. apply (agree_holds no_kappa s' ρ1 (h_post H) (proj1 (proj2 Hρ1)) Hpost).
      exact (Hfin ρ1 Hρ1).
Qed.
