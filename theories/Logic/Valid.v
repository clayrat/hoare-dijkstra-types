(** * The validity of a list of obligations

    - [all_valid]: every obligation of the list is valid.  The contracts
      state acceptance with it (Contracts.v), and the agreement of the
      two algorithms compares two lists with it (Vc/AgreeSpec.v);
    - [judge_valid]: if a sound oracle proves every obligation of the
      list ([all_proved] of [judge] of lecture 9), the list is valid.

    [judge_valid] depends only on [judge] and on the soundness of the
    oracle, so the guarantees of the three checkers take it from here:
    [check_prog_valid] and [check_client_valid] (HoareTy/Check.v),
    [check_program_valid] (Vc/Check.v), [check_heap_valid]
    (Heap/Check.v).  The module depends on lecture 9 only. *)

From Stdlib Require Import List.
From Liquid.Logic Require Import Obligation.
From Liquid.Refine Require Import Check(judge, all_proved).

Definition all_valid (obs : list obligation) : Prop := forall ob, In ob obs -> valid ob.

Lemma judge_valid : forall {C} (oracle : obligation -> verdict C) obs,
  oracle_sound oracle -> all_proved (judge oracle obs) = true -> all_valid obs.
Proof.
  intros C oracle obs Ho H ob Hin. apply (oracle_proved oracle ob Ho).
  unfold all_proved, judge in H. rewrite forallb_forall in H.
  exact (H (ob, oracle ob) (in_map (fun ob => (ob, oracle ob)) _ _ Hin)).
Qed.
