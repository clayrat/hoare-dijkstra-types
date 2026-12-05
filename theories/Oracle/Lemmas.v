(** * A table of lemmas

    An entry is an obligation with a name and a proof of its validity: a
    lemma proved in Rocq.  [lemma_oracle T oracle] asks [oracle] first,
    and only on [Unknown] looks the obligation up in [T] by syntactic
    equality — the label, the hypotheses in their order, the goal —
    answering [Proved] with the name of the lemma.  The certificate is
    the sum of the former one and a name.  Extraction erases the proofs,
    and the table becomes a list of names and obligations.

    The entries are not written by hand.  The match is exact, so the
    short form of the plan of the lecture, [m ≥ 0, x ≥ 0 ⊢ x + m ≥ 0],
    would match nothing: the obligation of the body of the loop also
    has [i < n] among its hypotheses, and its goal is the whole
    invariant after the substitution.  [table_of] makes the entries
    from the list of obligations of an example and a theorem that each
    of them is valid, proved by [lia] on the semantics in [Prop]
    ([lia_obligations], after [append_valid] of lecture 9).  When the
    generator changes, the entries change with it.

    [lemma_oracle_sound]: a sound inner oracle gives a sound oracle, by
    the proofs in the table. *)

From Stdlib Require Import String List Bool ZArith Lia.
Import ListNotations.
From Liquid.Logic Require Import Formula Obligation.

Local Open Scope list_scope.

Record lemma_entry : Type := mkLemma {
  lm_name : string;
  lm_ob : obligation;
  lm_valid : valid lm_ob
}.

Definition ob_eqb (o1 o2 : obligation) : bool :=
  (if label_eq_dec (ob_label o1) (ob_label o2) then true else false)
  && (if list_eq_dec formula_eq_dec (ob_hyps o1) (ob_hyps o2) then true else false)
  && formula_eqb (ob_goal o1) (ob_goal o2).

Lemma ob_eqb_eq : forall o1 o2, ob_eqb o1 o2 = true -> o1 = o2.
Proof.
  intros [l1 H1 g1] [l2 H2 g2] H. unfold ob_eqb, formula_eqb in H. cbn [ob_label ob_hyps ob_goal] in H.
  destruct (label_eq_dec l1 l2) as [<- | ]; [ | discriminate H].
  destruct (list_eq_dec formula_eq_dec H1 H2) as [<- | ]; [ | discriminate H].
  destruct (formula_eq_dec g1 g2) as [<- | ]; [reflexivity | discriminate H].
Qed.

Definition lookup (T : list lemma_entry) (ob : obligation) : option lemma_entry :=
  find (fun e => ob_eqb (lm_ob e) ob) T.

Lemma lookup_valid : forall T ob e, lookup T ob = Some e -> valid ob.
Proof.
  intros T ob e H. unfold lookup in H. apply find_some in H as [_ H].
  rewrite <- (ob_eqb_eq _ _ H). exact (lm_valid e).
Qed.

Section Lemmas.
  Context {C : Type} (T : list lemma_entry) (oracle : obligation -> verdict C).

  Definition lemma_oracle (ob : obligation) : verdict (C + string) :=
    match oracle ob with
    | Proved c => Proved (inl c)
    | Refuted m => Refuted m
    | Unknown why =>
        match lookup T ob with
        | Some e => Proved (inr (lm_name e))
        | None => Unknown why
        end
    end.

  Theorem lemma_oracle_sound : oracle_sound oracle -> oracle_sound lemma_oracle.
  Proof.
    intros Ho ob. pose proof (Ho ob) as H. unfold verdict_sound, lemma_oracle in *.
    destruct (oracle ob) as [c | m | why]; [exact H | exact H | ].
    destruct (lookup T ob) as [e | ] eqn:E; [exact (lookup_valid T ob e E) | exact I].
  Qed.
End Lemmas.

(** ** Entries from a theorem *)

(** One entry named [name] per obligation of [obs], with its proof
    taken from [H]. *)
Fixpoint table_of (name : string) (obs : list obligation)
  : (forall ob, In ob obs -> valid ob) -> list lemma_entry :=
  match obs with
  | [] => fun _ => []
  | ob :: obs' => fun H =>
      mkLemma name ob (H ob (or_introl eq_refl)) :: table_of name obs' (fun ob' Hin => H ob' (or_intror Hin))
  end.

(** Every obligation of a computed list by [lia] on the semantics: [H]
    is the membership in the list. *)
Ltac lia_obligations H :=
  vm_compute in H;
  repeat match goal with
         | H : _ \/ _ |- _ => destruct H as [H | H]
         | H : False |- _ => destruct H
         end;
  subst; intros ki ρ Hl Hh; unfold ob_holds in *; cbn -[Z.add] in *;
  repeat match goal with
         | H : Forall _ (_ :: _) |- _ => inversion H; subst; clear H
         | H : Forall _ [] |- _ => clear H
         end;
  cbn -[Z.add] in *; lia.
