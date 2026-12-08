(** * The statement of the agreement of the two algorithms

    One definition of [agree_at], the agreement at one program, shared
    by the contracts and the proofs: Contracts.v states
    [agree_obligations] and the agreement at the examples with it; the
    examples and Vc/AgreeAll.v prove it with it.  The premise and the
    two sides are written here only; the two sides are lists compared by
    [all_valid] of Logic/Valid.v.

    [agree_at] speaks of the functions of the interface of Contracts.v,
    taken here as variables in the order of that interface: Contracts.v
    applies it to the variables of its section, the proofs to the
    implementations — [mods_ok], [prog_obligations], [client_obligations],
    [number], [translate], [vc_obligations], [vc_mods_ok], [source_ok].
    The module depends only on the modules of stage 0 and on
    Logic/Valid.v, so Contracts.v imports it before its section. *)

From Stdlib Require Import String List.
From Liquid.Common Require Import Result.
From Liquid.Logic Require Import Formula Obligation.
From Hoare.Logic Require Import Valid.
From Hoare.Lang Require Import Syntax.
From Hoare.HoareTy Require Import Spec.
From Hoare.While Require Import Syntax.

Local Open Scope list_scope.

Section Agreement.

Variable mods_ok : hspec -> prog -> bool.
Variable prog_obligations : senv -> hspec -> prog -> list obligation.
Variable client_obligations : senv -> hspec -> prog -> client -> list obligation.
Variable number : wprog -> wprog.
Variable translate : wprog -> hspec * prog * client.
Variable vc_obligations : wprog -> list obligation.
Variable vc_mods_ok : wprog -> bool.
Variable source_ok : wprog -> result string unit.

(** For an admissible numbered program, the obligations of algorithm 1
    on the whole program are all valid exactly when those of algorithm 2
    on its translation are, and the syntactic checks of [modifies]
    agree. *)
Definition agree_at (W0 : wprog) : Prop :=
  let W := number W0 in
  source_ok W = Ok tt ->
  let '(Sp, P, cl) := translate W in
  (all_valid (vc_obligations W) <->
   all_valid (prog_obligations (w_delta W) Sp P ++ client_obligations (w_delta W) Sp P cl)) /\
  vc_mods_ok W = mods_ok Sp P.

End Agreement.
