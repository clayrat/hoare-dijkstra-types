(** * The heap variant: facts of [hwp]

    What the guarantee (Heap/Sound.v) needs of [hwp] of Heap/Wp.v.
    Nothing here speaks of a state.

    - The names under [len] after a substitution are those of the
      formula and those of the term put in ([flens_fsubst_int],
      [flens_fsubst_node]; [wlens_wmap] of Logic/Wpf.v lifts them to
      the formulas of wp).
    - [aliases_spec]: the aliases of [b] in [k] are exactly the names
      under [len] in [k] other than [b].
    - [pop_branches_sem]: let the branches of the rule of [pop b] over
      the names [As], [b] not among them, hold in a valuation ρ, and let
      every name of [As] at the address of [b] in ρ have the length of
      [b].  Then the continuation [w] holds in [shortv b ρ As]: ρ with
      [len b − 1] for the length of every name of [As] at the address
      of [b].  The addresses in ρ choose the branch.
    - [lensok k]: the names under [len] in [k] are address names of the
      triple.  Of another name a state says nothing, so the step of
      [pop] needs it.  The checker gives it for the terms and the
      conditions ([pterm_lens], [cond_lens]), and [hwp] of a command
      the checker accepts keeps it ([lensok_hwp]).

    The triple is an implicit argument of the lemmas; [lensok] takes it
    explicitly. *)

From Stdlib Require Import String List Bool ZArith Lia.
Import ListNotations.
From Liquid.Common Require Import Result.
From Liquid.Logic Require Import Formula Subst.
From Liquid.Refine Require Import Wp(wpf(..)).
From Liquid.Solver Require Import Diff(node(..), node_eqb, node_eqb_false).
From Liquid.Solver Require Import Elim(tsubst_node, fsubst_node).
From Hoare.Logic Require Import Wpf Wsem.
From Hoare.While Require Import Syntax.
From Hoare.Vc Require Import Term.
From Hoare.Heap Require Import Syntax Typing Wp.

Local Open Scope Z_scope.
Local Open Scope list_scope.

(** ** The names under [len] *)

Lemma tlens_tsubst_int : forall x u t a,
  In a (tlens (tsubst (add_int x u subst_empty) t)) -> In a (tlens t) \/ In a (tlens u).
Proof.
  intros x u t a. induction t as [y | z | t1 IH1 t2 IH2 | t1 IH1 t2 IH2 | k t IH | b]; cbn.
  - destruct (String.eqb y x); cbn; tauto.
  - tauto.
  - rewrite !in_app_iff. tauto.
  - rewrite !in_app_iff. tauto.
  - exact IH.
  - tauto.
Qed.

Lemma tlens_tsubst_node : forall b s t a,
  In a (tlens (tsubst_node (NLen b) s t)) -> In a (tlens t) \/ In a (tlens s).
Proof.
  intros b s t a. induction t as [y | z | t1 IH1 t2 IH2 | t1 IH1 t2 IH2 | k t IH | c]; cbn [tsubst_node tlens].
  - rewrite node_eqb_false by discriminate. cbn. tauto.
  - cbn. tauto.
  - rewrite !in_app_iff. tauto.
  - rewrite !in_app_iff. tauto.
  - exact IH.
  - destruct (node_eqb (NLen b) (NLen c)); cbn; tauto.
Qed.

Lemma flens_fsubst_int : forall x u p a,
  In a (flens (fsubst (add_int x u subst_empty) p)) -> In a (flens p) \/ In a (tlens u).
Proof.
  intros x u p a.
  induction p as [t1 t2 | t1 t2 | t1 t2 | b | k us | p IHp q IHq | p IHp q IHq | p IHp]; cbn [fsubst flens].
  1, 2, 3: rewrite !in_app_iff; intros [Hin | Hin]; apply tlens_tsubst_int in Hin; tauto.
  - intros [].
  - rewrite !in_flat_map. intros (u' & Hu' & Hin). apply in_map_iff in Hu' as (u0 & <- & Hu0).
    destruct u0 as [t | b0]; cbn in Hin; [ | destruct Hin].
    apply tlens_tsubst_int in Hin as [Hin | Hin]; [left; exists (UInt t); split; assumption | now right].
  - rewrite !in_app_iff. tauto.
  - rewrite !in_app_iff. tauto.
  - exact IHp.
Qed.

Lemma flens_fsubst_node : forall b s p a,
  In a (flens (fsubst_node (NLen b) s p)) -> In a (flens p) \/ In a (tlens s).
Proof.
  intros b s p a.
  induction p as [t1 t2 | t1 t2 | t1 t2 | b0 | k us | p IHp q IHq | p IHp q IHq | p IHp]; cbn [fsubst_node flens].
  1, 2, 3: rewrite !in_app_iff; intros [Hin | Hin]; apply tlens_tsubst_node in Hin; tauto.
  - intros [].
  - rewrite !in_flat_map. intros (u' & Hu' & Hin). apply in_map_iff in Hu' as (u0 & <- & Hu0).
    destruct u0 as [t | b1]; cbn in Hin; [ | destruct Hin].
    apply tlens_tsubst_node in Hin as [Hin | Hin]; [left; exists (UInt t); split; assumption | now right].
  - rewrite !in_app_iff. tauto.
  - rewrite !in_app_iff. tauto.
  - exact IHp.
Qed.

(** The names of [l] that [seen] has not: all of them, and no other. *)
Lemma fresh_names_spec : forall l seen x, In x (fresh_names seen l) <-> In x l /\ ~ In x seen.
Proof.
  induction l as [|y l IH]; intros seen x; cbn [fresh_names]; [cbn; tauto | ].
  assert (Hy : memb y seen = true <-> In y seen) by apply memb_In.
  destruct (memb y seen) eqn:Em.
  - rewrite IH. cbn [In]. split; [tauto | ].
    intros [[<- | Hin] Hs]; [destruct (Hs (proj1 Hy eq_refl)) | tauto].
  - cbn [In]. rewrite IH. cbn [In]. destruct (string_dec y x) as [<- | Hne]; [ | tauto].
    split; [intros _; split; [now left | ] | intros _; now left].
    intros Hs. apply Hy in Hs. discriminate Hs.
Qed.

(** The aliases of [b] in [k]: the names under [len] in [k] other
    than [b]. *)
Lemma aliases_spec : forall b k a, In a (aliases b k) <-> In a (wlens k) /\ a <> b.
Proof.
  intros b k a. unfold aliases. rewrite fresh_names_spec. cbn [In].
  split; intros [A B]; (split; [exact A | ]).
  - intros ->. apply B. now left.
  - intros [E | []]. apply B. now symmetry.
Qed.

(** ** The branches of [pop] *)

Lemma memb_cons : forall c a As, memb c (a :: As) = String.eqb c a || memb c As.
Proof. reflexivity. Qed.

Section Logic.
  Variable ki : kinterp.

  (** [shortv b ρ As]: [len b − 1] for the length of every name of
      [As] at the address of [b]. *)

  Definition shortv (b : string) (ρ : valuation) (As : list string) : valuation :=
    mkVal (vint ρ) (vbool ρ)
      (fun c => if memb c As && (vint ρ c =? vint ρ b) then vlen ρ b - 1 else vlen ρ c).

  (** The addresses in ρ choose a case for every name of [As]; where
      one address has one length, the hypotheses of the cases hold. *)
  Lemma pop_branches_sem : forall b As w ρ, ~ In b As ->
    (forall a, In a As -> vint ρ a = vint ρ b -> vlen ρ a = vlen ρ b) ->
    wsem ki ρ (pop_branches b As w) -> wsem ki (shortv b ρ As) w.
  Proof.
    intros b As. induction As as [|a As IH]; intros w ρ Hb Heq Hw; cbn [pop_branches] in Hw.
    - apply (proj1 (wsem_veq ki ρ (shortv b ρ []) w (conj (fun _ => eq_refl) (conj (fun _ => eq_refl) (fun _ => eq_refl))))).
      exact Hw.
    - assert (Hb' : ~ In b As) by (intros F; apply Hb; now right).
      assert (Heq' : forall c, In c As -> vint ρ c = vint ρ b -> vlen ρ c = vlen ρ b)
        by (intros c Hc; apply Heq; now right).
      assert (Hskip : vint ρ a <> vint ρ b -> veq (shortv b ρ As) (shortv b ρ (a :: As))).
      { intros Hne. split; [reflexivity | split; [reflexivity | ]]. intros c. cbn [shortv vlen].
        rewrite memb_cons. destruct (String.eqb_spec c a) as [-> | _]; [ | reflexivity].
        destruct (Z.eqb_spec (vint ρ a) (vint ρ b)); [contradiction | ]. now rewrite !andb_false_r. }
      cbn [wsem holds teval] in Hw. destruct Hw as (Hlt & Heqb & Hgt).
      destruct (Z.lt_total (vint ρ a) (vint ρ b)) as [L | [E | G]].
      + apply (proj1 (wsem_veq ki _ _ w (Hskip ltac:(lia)))). exact (IH w ρ Hb' Heq' (Hlt L)).
      + specialize (Heqb E (Heq a (or_introl eq_refl) E)).
        pose proof (IH _ ρ Hb' Heq' Heqb) as Hw'. apply wsem_node in Hw'.
        refine (proj1 (wsem_veq ki _ _ w _) Hw').
        split; [reflexivity | split; [reflexivity | ]]. intros c. cbn [vset_len shortv vlen teval shortened].
        rewrite memb_cons.
        assert (Hmb : memb b As = false).
        { destruct (memb b As) eqn:Em; [apply memb_In in Em; contradiction | reflexivity]. }
        rewrite Hmb. cbn [andb].
        destruct (String.eqb_spec c a) as [-> | _]; [ | reflexivity].
        cbn [orb andb]. now rewrite (proj2 (Z.eqb_eq _ _) E).
      + apply (proj1 (wsem_veq ki _ _ w (Hskip ltac:(lia)))). exact (IH w ρ Hb' Heq' (Hgt G)).
  Qed.
End Logic.

(** ** The names under [len] are address names *)

Section Lens.
  Context {H : htriple}.
  Variable sc : string.

  Definition lensok (w : wpf) : Prop := forall a, In a (wlens w) -> In a (h_addrs H).
  Definition tlensok (u : term) : Prop := forall a, In a (tlens u) -> In a (h_addrs H).

  Lemma lensok_subst : forall x u k, tlensok u -> lensok k -> lensok (wsubst (add_int x u subst_empty) k).
  Proof.
    intros x u k Hu Hk a Hin. unfold wsubst in Hin.
    destruct (wlens_wmap _ (fun a => In a (tlens u)) k (flens_fsubst_int x u) a Hin) as [Hin' | Hin'];
      [exact (Hk a Hin') | exact (Hu a Hin')].
  Qed.

  Lemma lensok_node : forall b c k, In c (h_addrs H) -> lensok k -> lensok (wsubst_node (NLen b) (shortened c) k).
  Proof.
    intros b c k Hc Hk a Hin. unfold wsubst_node in Hin.
    destruct (wlens_wmap _ (fun a => In a (tlens (shortened c))) k (flens_fsubst_node b (shortened c)) a Hin)
      as [Hin' | Hin']; [exact (Hk a Hin') | ].
    cbn in Hin'. destruct Hin' as [<- | []]. exact Hc.
  Qed.

  Lemma pterm_lens : forall t, hterm_ok H t = Ok tt -> tlensok (pterm t).
  Proof.
    induction t as [x | z | t1 IH1 t2 IH2 | t1 IH1 t2 IH2 | a | r a i IH]; cbn [hterm_ok pterm];
      intros Hok c Hin; cbn [tlens] in Hin.
    - destruct Hin.
    - destruct Hin.
    - apply bind_tt in Hok as [Ho1 Ho2].
      apply in_app_or in Hin as [Hin | Hin]; [exact (IH1 Ho1 c Hin) | exact (IH2 Ho2 c Hin)].
    - apply bind_tt in Hok as [Ho1 Ho2].
      apply in_app_or in Hin as [Hin | Hin]; [exact (IH1 Ho1 c Hin) | exact (IH2 Ho2 c Hin)].
    - destruct Hin as [<- | []]. exact (addr_ok_in _ Hok).
    - destruct Hin.
  Qed.

  Lemma cond_lens : forall b a, hcond_ok H b = Ok tt -> In a (flens (wcond_formula b)) -> In a (h_addrs H).
  Proof.
    intros b a Hok Hin. unfold hcond_ok in Hok. apply bind_tt in Hok as [_ Hok].
    destruct b as [t1 t2 | t1 t2 | t1 t2]; apply bind_tt in Hok as [Ho1 Ho2]; cbn [wcond_formula flens] in Hin;
      (apply in_app_or in Hin as [Hin | Hin]; [exact (pterm_lens t1 Ho1 a Hin) | exact (pterm_lens t2 Ho2 a Hin)]).
  Qed.

  Lemma lensok_wpTerm : forall t K, hterm_ok H t = Ok tt -> (forall u, tlensok u -> lensok (K u)) ->
    lensok (wpTerm sc t K).
  Proof.
    induction t as [x | z | t1 IH1 t2 IH2 | t1 IH1 t2 IH2 | a | r a i IH]; intros K Hok HK;
      cbn [wpTerm hterm_ok] in *.
    - apply HK. intros c [].
    - apply HK. intros c [].
    - apply bind_tt in Hok as [Ho1 Ho2]. apply (IH1 _ Ho1). intros u1 Hu1. apply (IH2 _ Ho2). intros u2 Hu2.
      apply HK. intros c Hin. cbn [tlens] in Hin. apply in_app_or in Hin as [Hin | Hin]; auto.
    - apply bind_tt in Hok as [Ho1 Ho2]. apply (IH1 _ Ho1). intros u1 Hu1. apply (IH2 _ Ho2). intros u2 Hu2.
      apply HK. intros c Hin. cbn [tlens] in Hin. apply in_app_or in Hin as [Hin | Hin]; auto.
    - apply HK. intros c [<- | []]. exact (addr_ok_in _ Hok).
    - apply bind_tt in Hok as [Hoa Hoi]. apply (IH _ Hoi). intros u Hu c Hin.
      cbn [wlens bounds flens tlens] in Hin. rewrite !in_app_iff in Hin. cbn [In] in Hin.
      destruct Hin as [[[[] | Hin] | [Hin | [<- | []]]] | Hin];
        [exact (Hu c Hin) | exact (Hu c Hin) | exact (addr_ok_in _ Hoa) | ].
      exact (HK (TVar r) (fun _ F => match F with end) c Hin).
  Qed.

  Lemma lensok_pop_branches : forall b As w, In b (h_addrs H) -> (forall a, In a As -> In a (h_addrs H)) ->
    lensok w -> lensok (pop_branches b As w).
  Proof.
    intros b As. induction As as [|a As IH]; intros w Hb HAs Hw; cbn [pop_branches]; [exact Hw | ].
    assert (Ha : In a (h_addrs H)) by (apply HAs; now left).
    assert (HAs' : forall c, In c As -> In c (h_addrs H)) by (intros c Hc; apply HAs; now right).
    intros c Hin. cbn [wlens flens tlens] in Hin.
    repeat (apply in_app_or in Hin as [Hin | Hin]);
      first [ destruct Hin as [<- | []]; assumption
            | destruct Hin
            | exact (IH _ Hb HAs' Hw c Hin)
            | exact (IH _ Hb HAs' (lensok_node a b w Hb Hw) c Hin) ].
  Qed.

  Lemma lensok_hwp : forall c k, hcmd_ok H c = Ok tt -> lensok k -> lensok (hwp sc c k).
  Proof.
    induction c as [ | x t | a i t | b | c1 IH1 c2 IH2 | b c1 IH1 c2 IH2 | r lp b inv body IH | r p];
      intros k Hok Hk; cbn [hwp hcmd_ok] in *.
    - exact Hk.
    - apply bind_tt in Hok as [_ Hok]. apply bind_tt in Hok as [_ Hok].
      apply (lensok_wpTerm _ _ Hok). intros u Hu. exact (lensok_subst x u k Hu Hk).
    - apply bind_tt in Hok as [Hoa Hok]. apply bind_tt in Hok as [Hoi Hot].
      apply (lensok_wpTerm _ _ Hoi). intros u Hu. apply (lensok_wpTerm _ _ Hot). intros _ _ c Hin.
      cbn [wlens bounds flens tlens] in Hin. rewrite !in_app_iff in Hin. cbn [In] in Hin.
      destruct Hin as [[[[] | Hin] | [Hin | [<- | []]]] | Hin];
        [exact (Hu c Hin) | exact (Hu c Hin) | exact (addr_ok_in _ Hoa) | exact (Hk c Hin)].
    - pose proof (addr_ok_in _ Hok) as Hb. unfold pop_rule. intros c Hin. cbn [wlens flens tlens] in Hin.
      rewrite !in_app_iff in Hin. cbn [In] in Hin. destruct Hin as [[[] | [<- | []]] | Hin]; [exact Hb | ].
      apply (lensok_pop_branches b (aliases b k) _ Hb) in Hin; [exact Hin | | exact (lensok_node b b k Hb Hk)].
      intros a Ha. exact (Hk a (proj1 (proj1 (aliases_spec b k a) Ha))).
    - apply bind_tt in Hok as [Ho1 Ho2]. exact (IH1 _ Ho1 (IH2 _ Ho2 Hk)).
    - apply bind_tt in Hok as [Hob Hok]. apply bind_tt in Hok as [Ho1 Ho2]. intros c Hin.
      cbn [wlens flens] in Hin. rewrite !in_app_iff in Hin.
      destruct Hin as [[Hin | Hin] | [Hin | Hin]];
        [exact (cond_lens b c Hob Hin) | exact (IH1 _ Ho1 Hk c Hin) | exact (cond_lens b c Hob Hin)
        | exact (IH2 _ Ho2 Hk c Hin)].
    - discriminate Hok.
    - discriminate Hok.
  Qed.
End Lens.

Arguments lensok : clear implicits.
Arguments tlensok : clear implicits.
