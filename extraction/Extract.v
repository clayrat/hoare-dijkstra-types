(** * Extraction driver

    Exports into generated/hoare.ml both algorithms, the translation,
    the inference of invariants, the oracles over an oracle, the heap
    variant and the examples of the lecture, with what they need of
    lecture 9: the logic, the difference solver, weakening.

    As in lecture 9, the integers of programs, valuations and
    certificates are the exact integers of Zarith (ExtrOcamlZBigInt),
    natural numbers too (ExtrOcamlNatBigInt), names are OCaml strings.
    The modules of both projects go into one file; a name defined in
    both is renamed by Rocq in its second copy ([find_fun0], [prim0]),
    which the printers do not use.  The proofs in the table of lemmas of
    Examples/Mult.v are erased: an entry is a name and an obligation.

    One local mapping: [decimal] and [decimal_of] of Lang/Names.v become
    the conversions of Zarith, below. *)

From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNativeString ExtrOcamlZBigInt ExtrOcamlNatBigInt.
From Stdlib Require Import String DecimalString.
From Liquid.Common Require Import Result Traced.
From Liquid.Logic Require Import Formula Subst Obligation.
From Liquid.Solver Require Import Prove.
From Liquid.Refine Require Import Wp(flatten).
From Liquid.Refine Require Import Check(accepted, all_proved, judge, client_scope).
From Hoare.Lang Require Import Names Syntax Store Typing Eval.
From Hoare.HoareTy Require Import Spec Gen Index Check.
From Hoare.While Require Import Syntax Mod Known Number Translate.
From Hoare.Vc Require Import Term Wp Check.
From Hoare.Infer Require Import LoopTemplate Infer.
From Hoare.Oracle Require Import Neq Lemmas.
From Hoare.Heap Require Import Syntax Typing Eval Wp Check.
From Hoare.Examples Require Import ReadCall Trace Sum ProcLoop Mult Pop.

Extraction Language OCaml.
Set Extraction Output Directory "generated".

(** [decimal] and [decimal_of] by the integers of Zarith.  In Rocq they
    go through [Nat.to_uint] and [Nat.of_uint], whose work is linear in
    the number, not in its digits: extracted as they are, the names
    [tmp.0] … [tmp.3999] allocate 686 MiB, and one [let_ok] of
    [tmp.10000000] 763 MiB.  The rules of the string are kept:
    [decimal] gives the shortest decimal notation, "0" for zero;
    [decimal_of] takes a nonempty string of the bytes 0–9, leading zeros
    allowed — [big_int_of_string] alone would also take a sign.  Their
    definitions go into the extract too, under other names, equal to
    them by [reflexivity]: regress.ml compares the two. *)
Definition decimal_unary (n : nat) : string := NilZero.string_of_uint (Nat.to_uint n).

Definition decimal_of_unary (s : string) : option nat :=
  match NilZero.uint_of_string s with Some d => Some (Nat.of_uint d) | None => None end.

Goal decimal_unary = decimal /\ decimal_of_unary = decimal_of.
Proof. split; reflexivity. Qed.

Extract Constant decimal => "Big_int_Z.string_of_big_int".
Extract Constant decimal_of =>
  "(fun s -> if s <> """" && Stdlib.String.for_all (fun c -> '0' <= c && c <= '9') s
             then Some (Big_int_Z.big_int_of_string s) else None)".

Extraction "hoare.ml"
  (* Logic and solver of lecture 9 *)
  ftrue ffalse fand fconj conjuncts kfree teval pevalb fsubst val_of_cmodel check_counter is_proved
  prove check_cert flatten accepted all_proved judge client_scope
  (* Names, the language with a state, its checker and evaluator *)
  rd_name cl_name loop_name copy_name old_name gh_name classify
  decimal decimal_of decimal_unary decimal_of_unary tmp_name let_ok
  prim_name find_fun ty_prog ty_client evalFuel
  (* Algorithm 2 *)
  hcontract_of spec_ok mods_ok gen windex prog_obligations client_obligations check_prog check_client
  (* Algorithm 1 and the translation *)
  wmod known main_Rs proc_Rs number translate wp vc_obligations trans_obligations
  program_ok source_ok translation_ok vc_mods_ok check_triple check_procs check_program trace_of
  (* Inference *)
  instantiate apply_prog erase_invs infer
  (* Oracles over an oracle *)
  neq_parts neq_oracle lookup lemma_oracle
  (* The heap variant *)
  hnumber ty_heap heval hrun hadm hval state_of_cmodel aliases hwp heap_obligations check_heap
  (* Examples *)
  read_prog call_prog p_pop p_true
  dXY ex1_pre ex1_post ex1_cmd ex1_prog
  dS sum_inv sum_cmd_with sum_cmd sum_pre sum_post sum_prog sum_open sum_quals quals_no_lower sum_template
  drain_proc procloop_prog
  dM mult_inv mult_cmd mult_pre mult_prog mult_obligations mult_table
  pop_cmd nonempty pop_triple pop_safe pop_alias.
