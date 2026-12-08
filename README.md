# hoare-dijkstra-types

The executable companion to lecture 10, Hoare logic, Hoare and Dijkstra
types. It is built around two algorithms on two syntaxes and the
translation between them:

1. **Algorithm 1: wp over WHILE commands.** Commands with integers and
   arrays, procedures with contracts `{P} p {Q} modifies X`, loops with
   invariants. `wp` goes back over the command and substitutes, as on the
   slide; a read `a[t]` gets the name of its value and the goal of its
   bounds, a loop is checked as a triple of its own under its invariant
   `I` and the stable context `R` computed by the pass Known, a procedure
   against its contract. The flat labelled obligations go to the difference
   solver of lecture 9.
2. **Algorithm 2: Hoare contracts over ANF with a state.** The language of
   lecture 9 with `read x` and `write x a` on the state, procedures with
   Hoare contracts (precondition on the state, postcondition on the result,
   the state before as `old.x` and after, `modifies`, ghost parameters).
   The generator walks forwards with the current names of the state
   variables and computes the index of a body; it is proved to be the
   unfolding of the index `wret`/`wbind` of the model.
3. **The translation ⟦c⟧** of a command into ANF, a loop into a recursive
   procedure `loop.j` whose contract is `{I ∧ R} _ {I ∧ ¬b}` with the
   modifies of its body and the ghost parameters `gh.y` for the values on
   entry to the enclosing procedure. The two algorithms are proved to give
   equivalent sets of obligations on every admissible program, so
   algorithm 1 inherits the operational guarantee of algorithm 2.

Around them: the numbering pass that names the reads, results and loops
once for both algorithms; the inference of loop invariants by the
weakening of lecture 9, rechecked by algorithm 1; two oracles over the
solver, one that splits a hypothesis `t ≠ u` into `t < u` and `u < t`, one
that answers from a table of lemmas proved in Rocq; and the heap variant:
arrays in a heap, immutable address names that may alias, its own checker
and evaluator, the rule of `pop b` by the cases of the addresses, and its
guarantee against that evaluator.

Definitions, algorithms and proofs are in Rocq, extracted to OCaml with the
exact integers of Zarith; a thin OCaml shell prints the demonstrations; a
hand-written native reference is compared with the extract. The code of
lecture 9 is the submodule `vendor/liquid-refinement-types`, never
changed here. The lecture plan is [plan-hoare.md](plan-hoare.md), the
implementation plan with its stages and readiness levels
[plan-hoare-impl.md](plan-hoare-impl.md); what was taken from other
projects is in [PORTING.md](PORTING.md).

## Build

```sh
git submodule update --init
make              # the Rocq development, the submodule first
make assumptions  # every proved contract is axiom-free
make demo         # the demonstrations 1–4 of the lecture, from the extract
make test         # regressions of the extract; the native reference against it
make check        # make, make assumptions and make test
make smt          # optional, needs z3 or cvc5
make clean        # this project only; the submodule keeps its build
```

Rocq 9.1.1 with its Stdlib; OCaml 4.14, dune 3.0 or later, ocamlfind and
zarith for the extraction and the native reference; z3 or cvc5 for
`make smt` only.

## Status

Level 2 of the implementation plan is reached: the operational guarantee
of algorithm 2 (stage 4), the agreement of the two algorithms at every
program and, from the two, the guarantee of algorithm 1 (stage 6) are
proved. Of level 3, the guarantee of the heap variant against its own
evaluator is proved too.

| Component | Status |
|---|---|
| names, the model `MonoHTT.v`, the contracts across the stages (stage 0) | done; the forms of names proved disjoint, `read` and `write` derived in the total model |
| ANF with a state, its checker and evaluator, the embedding of lecture 9 (stage 1) | done; typed programs are stuck only by bounds and empty arrays, more fuel keeps a value, admissible states stay admissible |
| Hoare contracts, the primitives, `gen` and its index (stage 2) | done; the contracts of the primitives agree with their semantics, `gen` is the unfolding of the index |
| algorithm 2: checking programs and clients (stage 3) | done; what a sound oracle accepts is accepted in the sense of the contracts |
| the operational guarantee of algorithm 2 (stage 4) | done; an accepted procedure keeps its contract at every value of its ghost parameters and is never stuck, and so does a client |
| algorithm 1 on all commands, the pass Known (stage 5) | done; the conditional lemma of Known stated, open |
| the translation, loops with ghost parameters, the agreement (stage 6) | done; the two algorithms agree at every admissible program, and a program accepted by algorithm 1, run through its translation, is never stuck: it times out or returns in an admissible state satisfying the postcondition |
| the inference of loop invariants (stage 7) | done; an inferred program differs in its invariants only and is accepted by algorithm 1 |
| the oracles over an oracle (stage 8) | done; both proved sound; the lemma of demonstration 3 proved by `lia` |
| the heap variant (stage 9) | done; demonstration 2 accepted with `a ≠ b` and stuck without it; the guarantee against its evaluator proved: a typed triple with valid obligations runs from every admissible state of its precondition without `Stuck`, into an admissible state of its postcondition |
| extraction, demonstrations 1–4, regressions, native reference (stage 10) | done |

## What is proved

[theories/Contracts.v](theories/Contracts.v) states every guarantee as a
`Prop`; a contract followed by `…_holds` is proved, one without is open.
`make assumptions` checks that the 30 proved contracts are closed under the
global context.

- **Names.** A name splits uniquely at its last dot; the generated forms
  `rd.N`, `cl.N`, `tmp.N`, `loop.j`, the copies `r.y`, `old.y` and `gh.y`
  are pairwise disjoint and read back by `classify`; the names a program
  binds are never generated ones.
- **The model.** `read` and `write` are derivable from `get`, `put`, `bind`
  and the rule of consequence in the total model of Hoare types over a
  monolithic state (`Model/MonoHTT.v`, `Model/ReadWrite.v`).
- **The evaluator.** More fuel keeps a value; a typed program from an
  admissible state is stuck only by the bounds of an array or the
  shortening of an empty one; a value comes with an admissible state.
- **Algorithm 2.** The contracts of the primitives, `set` and `pop`
  among them, agree with their semantics; `gen` is the flattening of the
  computed index; what `check_prog` and `check_client` accept with a sound
  oracle is typed, within its `modifies`, and has valid obligations.
- **The operational guarantee of algorithm 2.** A procedure of an accepted
  program, run on typed arguments from an admissible state, for any typed
  values of its ghost parameters under which the precondition holds, times
  out or returns with an admissible state, the postcondition and the
  variables outside `modifies` unchanged; it is never stuck
  (`hoare_fun_sound`). For fixed arguments and ghost values the run is a
  member of the model with fuel (`hoare_fun_in_STf`). An accepted client
  run from an admissible state of its precondition times out or ends in
  an admissible state of its postcondition (`hoare_client_sound`). The
  proof is one induction on fuel ([theories/HoareTy/Sound.v](theories/HoareTy/Sound.v)).
- **Algorithm 1.** What `check_program` accepts with a sound oracle is
  admissible (`source_ok`: the procedures of the table have distinct
  plain names, every `call` names one of them, every invariant mentions
  only Δ and, inside a procedure, `old.x`, no condition reads an array,
  the translation is typed, its contracts are scoped — the one
  predicate the checker and the statements about a source program
  share), passed the check of `modifies`, and its obligations are
  valid.
- **The agreement of the two algorithms.** For every numbered admissible
  program the obligations of algorithm 1 are all valid exactly when those
  of algorithm 2 on its translation are, and the two syntactic checks of
  `modifies` give the same answer (`agree_obligations`). Both lists are
  the flattening of a nested formula, `wp` of a command and the index of
  its translation, and the obligations of a formula are all valid exactly
  when it holds in every valuation with non-negative array lengths that
  satisfies its hypotheses
  ([theories/Logic/Wsem.v](theories/Logic/Wsem.v)). So the proof compares
  two statements, each over all such valuations of its side: the index
  holds in every valuation ρ of algorithm 2 with non-negative array
  lengths that satisfies the hypotheses exactly when `wp` holds in every
  valuation of algorithm 1 read off such a ρ and its current names μ,
  the one that gives every state variable the value of its current
  name. A simulation by induction on the command carries this
  equivalence through reads, writes, calls and loops
  ([theories/Vc/Sim.v](theories/Vc/Sim.v), over the relation of
  [theories/Vc/SimRel.v](theories/Vc/SimRel.v), for the commands that
  meet the conditions of [theories/Vc/SimCond.v](theories/Vc/SimCond.v)).
  It is not an equivalence valuation by valuation: where algorithm 1
  substitutes a term, algorithm 2 has a hypothesis that names it. For `x := 1 + 2` against
  `x = 0` the formula of algorithm 1 is the goal `1 + 2 = 0`, false in
  every valuation. The formula of algorithm 2 has, beside the trivial
  precondition of `+`, a node `WAll "tmp.0"` over the implication
  `tmp.0 = 1 + 2 ⇒ tmp.0 = 0`. In a fixed valuation `wsem` passes the
  node `WAll` and checks the implication at the value the valuation
  gives `tmp.0`: in the zero valuation it is true, in a valuation with
  `tmp.0 = 3` it is false. Neither list of obligations is valid, as the
  theorem asks (`agree_not_pointwise`). What the simulation asks of a
  program — the types of its variables, the forms of the names it binds,
  the scopes of the invariants and of the facts of Known, a stable
  context that mentions no variable its loop modifies — follows from
  `source_ok` ([theories/Vc/Source.v](theories/Vc/Source.v));
  [theories/Vc/AgreeAll.v](theories/Vc/AgreeAll.v) matches the two lists
  triple by triple. The agreement on the read `x := a[0]; y := x − x`, on
  `call p` with the body `pop a` and on a procedure with a loop over
  `old.a` and `old.x` (ghost parameters), proved before it directly, stays
  as three instances.
- **The guarantee of algorithm 1.** A program accepted by algorithm 1,
  run through its translation from an admissible state of its
  precondition, times out or ends in an admissible state of its
  postcondition; it is never stuck (`vc_sound`). By the agreement its
  translation is accepted by algorithm 2, and the guarantee is that of
  the client. Commands have no evaluator of their own: the run is that
  of the translation.
- **Inference.** An inferred program is the given one with other
  invariants and is accepted by algorithm 1.
- **The oracles over an oracle.** The split of `t ≠ u` is exact: the parts
  valid make the obligation valid, a counter-model of a part falsifies it;
  the oracle with a table of lemmas is sound for every table, an entry
  carrying the proof of its obligation. The obligations of demonstration 3
  are valid (by `lia` on the semantics), and the solver with their table
  accepts its program.
- **The heap.** What `check_heap` accepts with a sound oracle is typed and
  has valid obligations. Demonstration 2 is accepted with `a ≠ b`, split;
  without it the program is unsafe indeed: an admissible state of its
  precondition — one address, an array of one element — runs into
  `Stuck (SBounds [] 0 0)`.
- **The guarantee of the heap variant.** A triple typed by its checker
  whose obligations are all valid runs from every admissible state of its
  precondition without `Stuck`, into an admissible state of its
  postcondition (`heap_sound`). The variant has no loops and no calls, so
  its evaluator has no fuel and the run ends: no `Timeout` here. The
  proof ([theories/Heap/Sound.v](theories/Heap/Sound.v), with the
  valuations of a state in
  [theories/Heap/Valuation.v](theories/Heap/Valuation.v) and the facts of
  `hwp` in [theories/Heap/WpFacts.v](theories/Heap/WpFacts.v)) is one
  induction on the command, forward along the run. A state has many valuations:
  those that give every declared name its integer and `len a` the length
  of the array at the address of `a`; the value of a read is not in the
  logic, so the proof keeps the values read so far and the set of
  valuations that give them to the names `rd.N`. At `pop b` the
  addresses in a valuation choose one of the 3ᵏ branches of the rule,
  and the hypothesis `len a = len b` of a case `a = b` holds because one
  address has one array.

## Open

[theories/Contracts.v](theories/Contracts.v) states it precisely: the
conditional lemma of Known (`known_conditional`).

Not in this release: a shared continuation after a conditional.  The
translation copies the rest of a command into both branches, and both
algorithms give one set of obligations per path, so n conditionals in
sequence cost 2ⁿ (at n = 16, 65 536 obligations on either side). A
deliberate simplification for the programs of the lecture; larger
programs would need a join point in ANF and its checker, and
intermediate assertions or another generation of obligations.

Also open (level 3): the computed index denotes the composition of `wret`,
`wbind` and `wOf` in the model; the embedding of lecture 9 keeps its
obligations as a theorem (it is a test now); a congruence of lengths by
addresses, computed addresses, and calls and loops over the heap.

## What is checked on examples

- [theories/Tests.v](theories/Tests.v), by computation in Rocq, stage by
  stage: the checker (names, modes, ghost arguments, scopes of contracts),
  the evaluator, the embedding of lecture 9 (both evaluators agree up to a
  bound of fuel, and its programs without lists and clients without free
  variables get from algorithm 2 the obligations of its `gen`), the
  translations by hand, algorithm 2 on programs assembled by hand,
  numbering, both algorithms on all commands, Known, the procedures of
  loops and their ghost parameters, inference with its trace and its
  failures, the split of disequalities and the table of lemmas, the
  checker, evaluator and rule of `pop` of the heap variant, and malformed
  input refused at every step.
- [extraction/regress.ml](extraction/regress.ml): the demonstrations
  against [lecture10.expected](extraction/lecture10.expected), the answers
  the lecture relies on, every certificate and counter-model of the
  demonstrations checked on its obligation (a certificate per part after
  the split), malformed input refused, and the exact integers of Zarith
  beyond the machine `int` in both evaluators (a sum over `2^80`,
  addresses `2^70`) and in the solver; `decimal` and `decimal_of`, mapped
  to Zarith, against their definitions.
- [reference/](reference/): a native reference written by hand over the
  native logic and solver of lecture 9, in seven files:
  [native_std.ml](reference/native_std.ml) — what it takes from lecture 9,
  shared helpers, the formulas of wp, the state variables and the
  primitives, names; [native_anf.ml](reference/native_anf.ml) — the
  language with a state, its checker, algorithm 2;
  [native_while.ml](reference/native_while.ml) — WHILE commands,
  numbering, Known, the terms of algorithm 1;
  [native_translate.ml](reference/native_translate.ml) — the translation;
  [native_vc.ml](reference/native_vc.ml) — algorithm 1;
  [native_oracle.ml](reference/native_oracle.ml) — both oracles over an
  oracle; [native_heap.ml](reference/native_heap.ml) — the heap variant.
  Not inference and not the ANF evaluator. `make test`
  compares it with the extract ([diff.ml](reference/diff.ml)) on every
  WHILE program, every program with a state and every triple of the
  heap of the examples and of `Tests.v`, under four oracles, and on 32
  malformed programs with their error strings; the evidence of every
  verdict is checked on its obligation. The two difference solvers of
  lecture 9 differ on one obligation, the precondition of the recursive
  call of `loop.0` in the translation of demonstration 3: the one in
  Rocq eliminates the equality `tmp.4 = tmp.2 + tmp.3` first and is left
  with `0 ≤ x + m`, Unknown, the native one eliminates the others first
  and proves it. The divergence is listed and checked to occur.
- `make smt` ([smtcheck.ml](reference/smtcheck.ml), through `smt.ml` of
  lecture 9): z3 and cvc5 on every distinct obligation of those examples
  — a proof of either difference solver is unsat for both, a refutation
  sat, and every model they give falsifies its obligation.

## What is trusted

The Rocq kernel; the extraction to OCaml, with the integers as Zarith
integers and strings as OCaml strings, and `decimal` and `decimal_of` of
`Lang/Names.v` — the numbers in generated names — as the conversions of
Zarith, compared with their definitions by `regress.ml`
([extraction/Extract.v](extraction/Extract.v)); the OCaml printer and
demonstrations ([pretty.ml](extraction/pretty.ml),
[demos.ml](extraction/demos.ml)). Not trusted: the solver, whose answers
carry checked certificates; the pass Known, whose facts are goals on entry
to the loops; inference, whose result is rechecked; the split of
disequalities, proved sound. The open guarantees above are not proved:
what they claim is checked only on the examples. The native reference is
not covered by the proofs, and z3 and cvc5 are not used by the
guarantees.

## The modules and the lecture plan

| Module | Section of [plan-hoare.md](plan-hoare.md) |
|---|---|
| `Model/MonoHTT.v`, `Model/ReadWrite.v` | Хоаров тип над монолитным состоянием |
| `Lang/Names.v`, `Lang/Syntax.v`, `Lang/Store.v`, `Lang/Typing.v`, `Lang/Eval.v`, `Lang/EvalFacts.v` | Язык и соглашения |
| `Lang/Embed.v` | Язык и соглашения: ANF лекции 9 внутри языка лекции 10 |
| `Logic/Valid.v`, `Logic/Wpf.v`, `Logic/Wsem.v` | — (shared by both algorithms and the heap variant: the validity of a list of obligations, the operations on `wpf`; the meaning of `wpf` in one valuation, for the agreement and the guarantee of the heap variant) |
| `HoareTy/Spec.v`, `HoareTy/Gen.v`, `HoareTy/Index.v`, `HoareTy/Check.v`, `HoareTy/Chain.v`, `HoareTy/Env.v` | Ход изложения, §6: тройка как тип; алгоритм 2 |
| `HoareTy/Sound.v` | Ход изложения, §6: операционная гарантия алгоритма 2 |
| `While/Syntax.v`, `While/Mod.v`, `While/Number.v` | Язык и соглашения: команды WHILE |
| `While/Known.v` | Ход изложения, §3: циклы, правило постоянства |
| `While/Translate.v` | Язык и соглашения: перевод ⟦c⟧ |
| `Vc/Term.v`, `Vc/Wp.v`, `Vc/Check.v` | Ход изложения, §2–3: wp над состоянием, циклы; алгоритм 1 |
| `Vc/AgreeSpec.v`, `Vc/Agree.v`, `Vc/SimCond.v`, `Vc/SimRel.v`, `Vc/Sim.v`, `Vc/Source.v`, `Vc/AgreeAll.v` | Два основных алгоритма: согласованность |
| `Infer/LoopTemplate.v`, `Infer/Infer.v` | Ход изложения, §3: вывод инварианта; демонстрация 1 |
| `Oracle/Neq.v` | Ход изложения, §4; демонстрация 2 |
| `Oracle/Lemmas.v` | Сопровождающий артефакт: демонстрация 3, упражнение 4 |
| `Heap/Syntax.v`, `Heap/Typing.v`, `Heap/Eval.v`, `Heap/Wp.v`, `Heap/Check.v`, `Heap/Valuation.v`, `Heap/WpFacts.v`, `Heap/Sound.v` | Ход изложения, §4: алиасинг и нелокальность; упражнение 11 |
| `Examples/Trace.v` | Упражнение 1; демонстрация 4 |
| `Examples/Sum.v` | Язык и соглашения: суммирование; демонстрация 1 |
| `Examples/ReadCall.v`, `Examples/ProcLoop.v` | — (the agreement of the two algorithms) |
| `Examples/Pop.v` | Ход изложения, §4; демонстрация 2; упражнение 11 |
| `Examples/Mult.v` | Демонстрация 3; упражнение 4 |
| `Contracts.v`, `extraction/`, `reference/` | Сопровождающий артефакт |
