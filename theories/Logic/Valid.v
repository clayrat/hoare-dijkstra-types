(** * The validity of a list of obligations

    - [all_valid]: every obligation of the list is valid.  The contracts
      state acceptance with it (Contracts.v), and the agreement of the
      two algorithms compares two lists with it (Vc/AgreeSpec.v);
    - [judge_valid]: if a sound oracle proves every obligation of the
      list ([all_proved] of [judge] of lecture 9), the list is valid;
    - [all_valid] through [++], [::] and [emit]: an obligation that
      [emit] drops has the goal [true] and is valid.

    [judge_valid] depends only on [judge] and on the soundness of the
    oracle, so the guarantees of the three checkers take it from here:
    [check_prog_valid] and [check_client_valid] (HoareTy/Check.v),
    [check_program_valid] (Vc/Check.v), [check_heap_valid]
    (Heap/Check.v).  The module depends on lecture 9 only. *)

From Stdlib Require Import List.
Import ListNotations.
From Liquid.Logic Require Import Formula Obligation.
From Liquid.Refine Require Import Wp(emit).
From Liquid.Refine Require Import Check(judge, all_proved).

Definition all_valid (obs : list obligation) : Prop := forall ob, In ob obs -> valid ob.

Lemma judge_valid : forall {C} (oracle : obligation -> verdict C) obs,
  oracle_sound oracle -> all_proved (judge oracle obs) = true -> all_valid obs.
Proof.
  intros C oracle obs Ho H ob Hin. apply (oracle_proved oracle ob Ho).
  unfold all_proved, judge in H. rewrite forallb_forall in H.
  exact (H (ob, oracle ob) (in_map (fun ob => (ob, oracle ob)) _ _ Hin)).
Qed.

(** ** Lists of obligations *)

Lemma all_valid_nil : all_valid [] <-> True.
Proof. split; [auto | intros _ ob []]. Qed.

Lemma all_valid_cons : forall ob obs, all_valid (ob :: obs) <-> valid ob /\ all_valid obs.
Proof.
  intros ob obs. unfold all_valid. split.
  - intros H. split; [apply H; now left | intros ob' Hin; apply H; now right].
  - intros [H1 H2] ob' [<- | Hin]; auto.
Qed.

Lemma all_valid_app : forall obs1 obs2, all_valid (obs1 ++ obs2) <-> all_valid obs1 /\ all_valid obs2.
Proof.
  intros obs1 obs2. unfold all_valid. split.
  - intros H. split; intros ob Hin; apply H, in_or_app; auto.
  - intros [H1 H2] ob Hin. apply in_app_or in Hin as [Hin | Hin]; auto.
Qed.

Lemma all_valid_emit : forall l H g, all_valid (emit l H g) <-> valid (mkOb l H g).
Proof.
  intros l H g. unfold emit. destruct (is_ftrue g) eqn:E.
  - split; [intros _ | intros _; apply all_valid_nil; exact I].
    intros ki ρ _ _. exact (is_ftrue_holds ki ρ g E).
  - rewrite all_valid_cons, all_valid_nil. tauto.
Qed.
