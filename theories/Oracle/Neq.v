(** * The split of disequalities

    The difference solver drops a hypothesis [¬(t = u)]: its meaning
    [t < u ∨ u < t] is a disjunction, outside the graph.  So
    [a ≠ b, a = b ⊢ false] gets [Unknown]: the model [a = b] of the
    graph violates the dropped hypothesis and is no counter-model.
    [neq_oracle] replaces every conjunct [¬(t = u)] of the hypotheses by
    one of the two cases [t < u] and [u < t] and asks the inner oracle
    on every combination: n disequalities give 2ⁿ obligations, the
    cases of the first hypothesis varying slowest.  An obligation
    without them goes to the inner oracle as it is.

    The verdict: [Proved] with the list of certificates of the parts, in
    order, if every part is proved; otherwise the first [Refuted] or
    [Unknown].  The certificates stay those of the inner oracle: cycles
    for the difference solver.

    [neq_parts_valid]: the parts valid make the obligation valid, since
    [¬(t = u)] gives one of the two cases in every valuation.
    [neq_parts_falsify]: a counter-model of a part falsifies the
    obligation, since either case gives [¬(t = u)].  Hence
    [neq_oracle_sound]: a sound inner oracle gives a sound oracle. *)

From Stdlib Require Import String List Bool ZArith Lia.
Import ListNotations.
From Liquid.Logic Require Import Formula Obligation.

Local Open Scope list_scope.

(** ** The parts of an obligation *)

Definition is_neq (h : formula) : bool := match h with FNot (FEq _ _) => true | _ => false end.

Definition alts (h : formula) : list formula :=
  match h with FNot (FEq t u) => [FLt t u; FLt u t] | _ => [h] end.

(** One element of every list, in every combination. *)
Fixpoint choices {A} (l : list (list A)) : list (list A) :=
  match l with
  | [] => [[]]
  | xs :: l' => flat_map (fun x => map (cons x) (choices l')) xs
  end.

Definition neq_parts (ob : obligation) : list obligation :=
  let hs := flat_map conjuncts (ob_hyps ob) in
  if existsb is_neq hs then map (fun hs' => mkOb (ob_label ob) hs' (ob_goal ob)) (choices (map alts hs))
  else [ob].

(** ** The oracle *)

Section Neq.
  Context {C : Type} (oracle : obligation -> verdict C).

  Fixpoint judge_all (obs : list obligation) : verdict (list C) :=
    match obs with
    | [] => Proved []
    | ob :: obs' =>
        match oracle ob with
        | Proved c =>
            match judge_all obs' with
            | Proved cs => Proved (c :: cs)
            | Refuted m => Refuted m
            | Unknown why => Unknown why
            end
        | Refuted m => Refuted m
        | Unknown why => Unknown why
        end
    end.

  Definition neq_oracle (ob : obligation) : verdict (list C) := judge_all (neq_parts ob).
End Neq.

(** ** The parts mean the obligation *)

Lemma choices_In : forall {A} (l : list (list A)) c,
  In c (choices l) <-> Forall2 (fun x xs => In x xs) c l.
Proof.
  intros A l. induction l as [|xs l IH]; intros c; cbn.
  - split; [intros [<- | []]; constructor | intros H; inversion H; now left].
  - rewrite in_flat_map. split.
    + intros (x & Hx & Hc). apply in_map_iff in Hc as (c' & <- & Hc'). constructor; [exact Hx | apply IH, Hc'].
    + intros H. inversion H as [|x xs' c' l' Hx Hc']; subst.
      exists x. split; [exact Hx | apply in_map, IH, Hc'].
Qed.

Lemma alts_sound : forall ki ρ h x, In x (alts h) -> holds ki ρ x -> holds ki ρ h.
Proof.
  intros ki ρ h x Hin Hx. destruct h; cbn in Hin; try (destruct Hin as [<- | []]; exact Hx).
  destruct h; cbn in Hin; try (destruct Hin as [<- | []]; exact Hx).
  cbn. destruct Hin as [<- | [<- | []]]; cbn in Hx; lia.
Qed.

Lemma alts_complete : forall ki ρ h, holds ki ρ h -> exists x, In x (alts h) /\ holds ki ρ x.
Proof.
  intros ki ρ h Hh.
  assert (Hself : In h (alts h) -> exists x, In x (alts h) /\ holds ki ρ x)
    by (intros Hin; exists h; split; [exact Hin | exact Hh]).
  destruct h as [ | | | | | | | p]; try (apply Hself; cbn; left; reflexivity).
  destruct p; try (apply Hself; cbn; left; reflexivity).
  cbn in Hh. destruct (Z.lt_trichotomy (teval ρ t1) (teval ρ t2)) as [H | [H | H]].
  - exists (FLt t1 t2). split; [left; reflexivity | exact H].
  - contradiction.
  - exists (FLt t2 t1). split; [right; left; reflexivity | exact H].
Qed.

Lemma choices_sound : forall ki ρ hs c,
  Forall2 (fun x xs => In x xs) c (map alts hs) -> Forall (holds ki ρ) c -> Forall (holds ki ρ) hs.
Proof.
  intros ki ρ hs. induction hs as [|h hs IH]; intros c H2 Hc; [constructor | ].
  inversion H2 as [|x xs c' l' Hx Hc']; subst. inversion Hc as [|? ? Hhx Hhc]; subst.
  constructor; [exact (alts_sound ki ρ h x Hx Hhx) | exact (IH c' Hc' Hhc)].
Qed.

Lemma choices_complete : forall ki ρ hs, Forall (holds ki ρ) hs ->
  exists c, Forall2 (fun x xs => In x xs) c (map alts hs) /\ Forall (holds ki ρ) c.
Proof.
  intros ki ρ hs H. induction H as [|h hs Hh _ IH]; [exists []; split; constructor | ].
  destruct IH as (c & H2 & Hc). destruct (alts_complete ki ρ h Hh) as (x & Hx & Hhx).
  exists (x :: c). split; constructor; assumption.
Qed.

Lemma hyps_conjuncts : forall ki ρ H, Forall (holds ki ρ) (flat_map conjuncts H) <-> Forall (holds ki ρ) H.
Proof.
  intros ki ρ H. induction H as [|h H IH]; cbn; [tauto | ].
  rewrite Forall_app, IH, <- holds_conjuncts.
  split; [intros [H1 H2]; constructor; auto | intros H'; inversion H'; auto].
Qed.

(** The parts valid, the obligation valid. *)
Theorem neq_parts_valid : forall ob, (forall p, In p (neq_parts ob) -> valid p) -> valid ob.
Proof.
  intros ob H. unfold neq_parts in H. destruct (existsb is_neq (flat_map conjuncts (ob_hyps ob))).
  - intros ki ρ Hl Hh. apply hyps_conjuncts in Hh.
    destruct (choices_complete ki ρ _ Hh) as (c & H2 & Hc).
    apply (H (mkOb (ob_label ob) c (ob_goal ob))); [ | exact Hl | exact Hc].
    apply in_map_iff. exists c. split; [reflexivity | apply choices_In, H2].
  - apply H. left. reflexivity.
Qed.

(** A counter-model of a part, a counter-model of the obligation. *)
Theorem neq_parts_falsify : forall ob p ρ, In p (neq_parts ob) -> falsifies ρ p -> falsifies ρ ob.
Proof.
  intros ob p ρ Hin (Hl & Hh & Hg). unfold neq_parts in Hin.
  destruct (existsb is_neq (flat_map conjuncts (ob_hyps ob))).
  - apply in_map_iff in Hin as (c & <- & Hc). apply choices_In in Hc. cbn in Hh, Hg.
    split; [exact Hl | split; [ | exact Hg]].
    apply hyps_conjuncts. exact (choices_sound no_kappa ρ _ c Hc Hh).
  - destruct Hin as [<- | []]. split; [exact Hl | split; assumption].
Qed.

Lemma judge_all_sound : forall {C} (oracle : obligation -> verdict C), oracle_sound oracle ->
  forall obs,
    match judge_all oracle obs with
    | Proved _ => forall p, In p obs -> valid p
    | Refuted m => exists p, In p obs /\ falsifies (val_of_cmodel m) p
    | Unknown _ => True
    end.
Proof.
  intros C oracle Ho obs. induction obs as [|ob obs IH]; cbn; [intros p [] | ].
  pose proof (Ho ob) as Hob. unfold verdict_sound in Hob.
  destruct (oracle ob) as [c | m | why]; [ | exists ob; split; [left; reflexivity | exact Hob] | exact I].
  destruct (judge_all oracle obs) as [cs | m | why]; [ | | exact I].
  - intros p [<- | Hp]; [exact Hob | exact (IH p Hp)].
  - destruct IH as (p & Hp & Hf). exists p. split; [right; exact Hp | exact Hf].
Qed.

Theorem neq_oracle_sound : forall {C} (oracle : obligation -> verdict C),
  oracle_sound oracle -> oracle_sound (neq_oracle oracle).
Proof.
  intros C oracle Ho ob. unfold verdict_sound, neq_oracle.
  pose proof (judge_all_sound oracle Ho (neq_parts ob)) as H.
  destruct (judge_all oracle (neq_parts ob)) as [cs | m | why]; [ | | exact I].
  - exact (neq_parts_valid ob H).
  - destruct H as (p & Hp & Hf). exact (neq_parts_falsify ob p _ Hp Hf).
Qed.
