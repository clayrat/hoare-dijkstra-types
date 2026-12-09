# OCaml reference for lecture 10

- [liquid_native.ml](../vendor/liquid-refinement-types/reference/liquid_native.ml) — lecture 9 logic and difference-constraint solver.
  - [smt.ml](../vendor/liquid-refinement-types/reference/smt.ml) — SMT-LIB translation, solver invocation and model parsing.
  - [native_std.ml](native_std.ml) — shared formulas, obligations, weakest-precondition trees, types and names.
    - [native_anf.ml](native_anf.ml) — stateful ANF, its type checker and Hoare contracts. Algorithm 2 generates obligations and computes the weakest-precondition index.
    - [native_while.ml](native_while.ml) — WHILE syntax, numbering, the `Known` analysis and weakest preconditions for terms.
      - [native_translate.ml](native_translate.ml) — translates WHILE to ANF and turns loops into recursive procedures.
        - [native_vc.ml](native_vc.ml) — algorithm 1 for WHILE verification conditions, program checks and traces comparing both algorithms.
      - [native_heap.ml](native_heap.ml) — heap type checker, evaluator and verification conditions for commands with aliased arrays.
    - [native_oracle.ml](native_oracle.ml) — oracle wrappers for splitting disequalities and looking up lemmas.
- [hoare.ml](../extraction/Extract.v) — OCaml implementation generated from Rocq. The link opens its extraction specification.
  - [examples.ml](examples.ml) — shared test inputs, written in the extracted syntax.
  - [bridge.ml](bridge.ml) — converts between extracted and native representations.
    - [harness.ml](harness.ml) — shared check counts and verdict kinds; when a comparison fails, prints where the two native values first differ, as constructors where both print alike.
      - [diff.ml](diff.ml) — compares the two implementations on the same inputs.
      - [smtcheck.ml](smtcheck.ml) — checks solver verdicts against Z3 and cvc5 and validates countermodels.
