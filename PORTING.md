# Porting log

Every definition or proof taken from another project is recorded here: source
repository, commit, paths and the changes made. Ported proofs are re-checked
by this project's build.

## The submodule

`vendor/liquid-refinement-types` is
[liquid-refinement-types](https://github.com/clayrat/liquid-refinement-types)
at `4f92ec0` on `main`, the artifact of lecture 9. It is never changed here
and is built by its own Makefile (`make vendor`, run by `make rocq`); its
modules are mapped to the logical prefix `Liquid`.

Where a module of lecture 9 also defines names that this project defines
again, only the names listed below are imported (`Require Import M(names)`),
so the new definitions do not clash with the old ones.

| Here | From the submodule | Taken | New here instead |
|---|---|---|---|
| `theories/Lang/Syntax.v` | `Lang/Syntax.v` | `ty`, `ty_eq_dec`, `ty_eqb`, `atom`, `cmp`, `cond`, re-exported | `prim`, `expr`, `fundef`, `prog`, `find_fun`, `prim_name`: closed types cannot be extended (plan, decision 1) |
| `theories/Lang/Store.v` | `Lang/Eval.v` | `value`, `env`, re-exported | `stuck` with `SEmpty` and `SAbsent`; `answer` whose `Value` carries the final state |
| `theories/Lang/Names.v` | `Lang/Typing.v` | `has_dot`, `nu` | `reserved` (also `old` and `gh`), and `classify` with its round trips in place of `reserved_copy` and `copy_inj` |
| `theories/HoareTy/Spec.v` | `Refine/Env.v`, `Refine/Spec.v`, `Lang/Typing.v`, `Lang/Eval.v` | `hold` (with it `val_of_env`), `scoped`; the record `contract` for the primitives only, `scope_of`; `nu`, `distinct` with `distinct_NoDup`; `bind_params` | the record `hcontract` for procedures; the environments of a contract with their lookups; `prim_params`, `prim_contract` on the new `prim`; `spec_ok`, `mods_ok` |
| `theories/Contracts.v` | `Lang/Eval.v`, `Lang/Typing.v`, `Refine/Env.v`, `Refine/Spec.v`, `Refine/Wp.v`, `Refine/Check.v`, `Solver/Prove.v` | `bind_params`, `has_dot`, `nu`, `hold`, `contract`, `flatten`, `accepted`, `prove`, `prove_sound` | — |
| `theories/Lang/Typing.v` | `Lang/Typing.v`, `Refine/Spec.v` | `tenv`, `atom_ty`, `atoms_ty`, `tys_eqb`, `args_ok`, `cond_ok`, `distinct` with their lemmas `ty_eqb_eq`, `ty_eqb_refl`, `tys_eqb_eq`, `args_ok_atoms_ty`, `distinct_NoDup`, `NoDup_map_inj`; `scope_of` | `prim_sig`, `fresh_ok` (with the mode and Δ), `ty_expr`, `ty_fun`, `ty_prog` and the rest of the checker |
| `theories/Lang/Eval.v` | `Lang/Eval.v` | `eval_atom`, `eval_atoms`, `eval_cmp`, `eval_cond`, `bind_params` | `get_at`, `eval_prim`, `evalFuel`; the facts of the operations on arrays `in_bounds_spec`, `replace_nth_length`, `removelast_length` |
| `theories/Lang/EvalFacts.v` | `Lang/Eval.v`, `Lang/Typing.v` | `eval_atom`, `eval_atoms`, `eval_cmp`, `eval_cond`, `bind_params`; `tenv`, `atom_ty`, `atoms_ty`, `args_ok`, `cond_ok`, `ty_eqb_eq`, `args_ok_atoms_ty` | the facts of `Lang/EvalFacts.v` again, over the boolean `has_ty` of `Store.v` |
| `theories/Lang/Embed.v` | `Lang/Syntax.v`, `Lang/Eval.v` | required, not imported: named through the aliases `L` and `LE` | — |
| `theories/Logic/Valid.v` | `Refine/Wp.v`, `Refine/Check.v` | `emit`; `judge`, `all_proved` | `all_valid` with its lemmas over lists (`all_valid_app`, `all_valid_emit`); `judge_valid`, used by the guarantees of the three checkers |
| `theories/Logic/Wpf.v` | `Refine/Wp.v`, `Solver/Diff.v`, `Solver/Elim.v` | `wpf`, `flatten`; `node`; `fsubst_node` | `walls`, `flatten_walls`, `wmap`, `wsubst`, `wsubst_node`, used by algorithm 2 (the index), algorithm 1 and the heap variant; `wlens`, the names under `len` in a formula of wp, with `wlens_wmap` |
| `theories/Logic/Wsem.v` | `Refine/Spec.v`, `Refine/Wp.v`, `Solver/Diff.v`, `Solver/Elim.v` | `extend`; `wpf`, `flatten`; `node` with `node_eqb`, `node_eqb_refl`, `node_eqb_false`; `tsubst_node`, `asubst_node`, `fsubst_node` | `wsem`, the meaning of a formula of wp in one valuation, `wvalid`, `flatten_sem`; `wsem_lens`: one meaning in two valuations with the same integers and booleans and the same lengths at the names of `wlens`; `veq`, the equality of valuations at every name; `vset_int`, `vset_len`, a valuation with one integer or one length changed, and `holds_len_node`, `wsem_node`: a term put for `len a` is the change of that length (`fsubst_node_holds` of lecture 9 covers only a term of the same value); lecture 9 reads `wpf` only through `flatten` |
| `theories/HoareTy/Gen.v` | `Refine/Spec.v`, `Refine/Wp.v`, `Lang/Typing.v` | `aterm`, `bind_atom`, `inst_subst`, `res_subst`, `pre_inst`, `post_inst`, `atom_type`, `cond_formula`, `extend`; `emit`; `tenv`, `nu` | `gen` with the current names μ, and the instances of a Hoare contract at a call and at `return` |
| `theories/HoareTy/Index.v` | `Refine/Spec.v`, `Refine/Wp.v`, `Lang/Typing.v` | as `Gen.v`, and `wpf`, `flatten` | `windex` in place of `wp` |
| `theories/HoareTy/Chain.v` | `Refine/Env.v`, `Refine/Spec.v`, `Lang/Eval.v` | `hold`, `val_of_env`, `vlen_assoc`, `scoped` with `names_of_iff`, `names_len_iff`, `holds_agree_ctx`, the lookups `s_int_bind`, `s_bool_bind`, `arr_image_bind`; `aterm`, `abatom`, `bind_atom`, `inst_subst`, `len_ty`, `cond_formula`; `eval_atom`, `eval_atoms`, `eval_cond` | the substitutions of `gen` as chains of bindings (`bind_all`, `chain_hold`) |
| `theories/HoareTy/Env.v` | `Refine/Env.v`, `Refine/Spec.v`, `Lang/Eval.v`, `Lang/Typing.v` | `hold`, `val_of_env`, `vlen_assoc`, `scoped` with `scoped_names`, `holds_assoc_agree`, `contract_ok_scoped`; `c_pre`, `c_post`, `bind_atom`, `res_subst`, `pre_inst`, `post_inst`, `contract_ok`; `eval_atom`, `eval_atoms`, `eval_cond`, `bind_params`; `nu`, `tenv`, `atom_ty`, `atoms_ty`, `cond_ok`, `distinct_NoDup`, `ty_eqb_eq`, `args_ok_atoms_ty` | `post_hold`, `pre_hold`, `prim_pre_hold`, `prim_post_hold` in place of `pre_inst_hold`, `post_inst_hold` and `ret_inst_hold`, by `chain_hold` of `HoareTy/Chain.v`; the names of a contract and the environments of a run |
| `theories/HoareTy/Check.v` | `Refine/Spec.v`, `Refine/Check.v` | `extend`; `judge`, `accepted`, `client_scope` | `pre_hyps` over `hcontract`; the obligations and the checks of the program and the client |
| `theories/HoareTy/Sound.v` | `Refine/Env.v`, `Refine/Spec.v`, `Refine/Sound.v`, `Refine/Check.v`, `Lang/Eval.v`, `Lang/Typing.v` | `hold`, `scoped`, `scoped_names`, `scoped_mono`, `holds_assoc_agree`, `extend_Forall`, `fold_extend_Forall`; `atom_type`, `cond_formula`, `extend`, `pre_inst`, `post_inst`, `res_subst`; `emit_hold`; `client_scope`; `eval_atom`, `eval_atoms`, `eval_cond`, `bind_params`; `nu`, `tenv`, `atom_ty`, `ty_eqb_eq`, `args_ok_atoms_ty` | `fun_ok`, `expr_ok` and `guarantee` with a state; the invariant `inv` of the walk of `gen` |
| `theories/Vc/Term.v` | `Refine/Wp.v` | `wpf` | `wpTerm` |
| `theories/While/Known.v` | `Refine/Spec.v`, `Refine/Env.v` | `extend`; `fnames` | the pass Known and the table of the stable contexts R |
| `theories/While/Translate.v` | `Refine/Env.v` | `fnames` | the translation of WHILE programs into algorithm 2 |
| `theories/Vc/Wp.v` | `Refine/Spec.v`, `Refine/Wp.v`, `Solver/Diff.v` | `extend`; `wpf`, `flatten`; `node` | the substitutions of a call and a loop, `wp` over commands, the triples of the bodies of loops |
| `theories/Vc/Check.v` | `Lang/Typing.v`, `Refine/Spec.v`, `Refine/Wp.v`, `Refine/Check.v` | `distinct`; `extend`, `scope_of`; `wpf`, `flatten`; `judge`, `accepted`, `client_scope` | the obligations of algorithm 1 and its checks; the obligations of the translation and the trace of both algorithms |
| `theories/Vc/Agree.v` | `Refine/Spec.v`, `Refine/Wp.v` | `scope_of`, `names_of`, `names_len`, `extend`; `emit` | the agreement at one program and the transfer of valuations |
| `theories/Vc/SimCond.v` | `Lang/Typing.v`, `Refine/Env.v` | `nu`; `scoped` | what the simulation asks of a command and `Vc/Source.v` establishes: `wterm_ok`, `wcond_ok`, `proc_fact`, `loop_fact`, `cmd_ok`, `wcmd_ok` |
| `theories/Vc/SimRel.v` | `Lang/Typing.v`, `Refine/Env.v`, `Refine/Spec.v`, `Refine/Wp.v`, `Solver/Diff.v` | `nu`; `fnames`, `scoped` with `scoped_fv`, `names_of_iff`, `names_len_iff`; `aterm`, `abatom`, `bind_atom`; `wpf`; `node` | the simulation relation: the valuation of algorithm 1 read off the valuation and the current names of algorithm 2 (`view`), the invariant `Inv`, `sim` and its general rules |
| `theories/Vc/Sim.v` | `Lang/Typing.v`, `Refine/Env.v`, `Refine/Spec.v`, `Refine/Wp.v` | `nu`; `fnames`, `scoped`; `aterm`, `bind_atom`, `inst_subst`, `res_subst`, `pre_inst`, `post_inst`, `cond_formula`; `wpf` | the simulation of the two walks by induction on terms and commands (`trTerm_sim`, `tr_sim`), and the agreement of a triple (`main_agree`, `proc_agree`, `loop_agree`) |
| `theories/Vc/Source.v` | `Lang/Typing.v`, `Refine/Env.v`, `Refine/Spec.v`, `Refine/Wp.v` | `tenv`, `atom_ty`, `atoms_ty`, `args_ok`, `cond_ok`, `args_ok_atoms_ty`, `nu`, `distinct`, `distinct_NoDup`, `ty_eqb_eq`; `fnames`, `scoped` with `scoped_fv`, `scoped_intro`, `scoped_mono`, `names_of_iff`, `names_len_iff`; `extend`, `scope_of`, `len_ty`, `names_of`, `names_len`; `wpf`, `flatten` | what an admissible program gives the simulation: the names of `number`, the types read back from the translation (`tr_good`), the facts of Known (`known_facts`), one triple (`triple_ok`, `triple_loops`) |
| `theories/Vc/AgreeAll.v` | `Lang/Typing.v`, `Refine/Env.v`, `Refine/Spec.v`, `Refine/Wp.v`, `Refine/Check.v` | `tenv`, `nu`, `distinct`, `distinct_NoDup`; `fnames`, `scoped`, `scoped_mono`; `extend`, `scope_of`; `wpf`, `flatten`; `client_scope` | the agreement at every program (`agree_all`): the two lists of obligations triple by triple, the two checks of `modifies` |
| `theories/Examples/ReadCall.v` | `Refine/Spec.v`, `Refine/Wp.v` | `scope_of`, `extend`; `emit` | — |
| `theories/Examples/ProcLoop.v` | `Refine/Spec.v`, `Refine/Wp.v` | `scope_of`, `extend`; `emit` | — |
| `theories/Infer/LoopTemplate.v` | `Lang/Typing.v`, `Liquid/Weaken.v`, `Liquid/Template.v` | `distinct`; `kdecl`, `solution`, `apply_sol`; `hole` with `hl_name`, `hl_quals` | templates by the names of loops, `instantiate` over commands, `apply_prog`, `erase_invs` |
| `theories/Infer/Infer.v` | `Refine/Check.v`, `Liquid/Horn.v`, `Liquid/Weaken.v`, `Liquid/Template.v` | `accepted`, `all_proved`; `horn_of`; `kdecl`, `solution`, `wevent`, `wfail`, `weaken`, `initial`; `kdecls_ok` | `ianswer` over programs WHILE, `infer`, `infer_checked` |
| `theories/Examples/Sum.v` | `Liquid/Template.v` | `hole` | — |
| `theories/Heap/Typing.v` | `Lang/Typing.v` | `distinct` | the checker of the heap variant: two kinds of names, its own scope of formulas, no loops and calls |
| `theories/Heap/Wp.v` | `Refine/Wp.v`, `Solver/Diff.v` | `wpf`; `node` | `hwp` with the rule of `pop` by the cases of the addresses |
| `theories/Heap/Check.v` | `Refine/Spec.v`, `Refine/Wp.v`, `Refine/Check.v` | `extend`; `wpf`, `flatten`; `judge`, `accepted`, `client_scope` | `heap_obligations`, `check_heap`, `check_heap_valid` |
| `theories/Heap/WpFacts.v` | `Refine/Wp.v`, `Solver/Diff.v`, `Solver/Elim.v` | `wpf`; `node` with `node_eqb`, `node_eqb_false`; `tsubst_node`, `fsubst_node` | the facts of `hwp` that the guarantee of the heap variant needs: the names under `len` after a substitution, `aliases_spec`, the branches of `pop` in one valuation (`pop_branches_sem`), `lensok_hwp` |
| `theories/Heap/Sound.v` | `Refine/Wp.v`, `Refine/Check.v` | `wpf`; `client_scope` | the guarantee of the heap variant against its evaluator (`heap_guarantee`), with `term_sound` and `cmd_sound` |
| `theories/Tests.v` | `Lang/Typing.v`, `Refine/Check.v`, `Refine/Wp.v`, `Solver/Prove.v`, `Liquid/Weaken.v`, `Liquid/Template.v`, `Examples/*.v` | `nu`, `accepted`, `wpf`, `prove`, `kdecl`, `kd_formals`, `wevent`, `hole`; the client of lecture 9 and the examples required, not imported, and named by their modules; `Sum` by its full path `Liquid.Examples.Sum`, since `Hoare.Examples.Sum` has the same short name | — |

`Common/Assoc.v`, `Common/Result.v`, `Common/Traced.v`, `Logic/Formula.v`,
`Logic/Subst.v` and `Logic/Obligation.v` are imported whole. Obligations keep the type `label` of lecture 9: its
constructors `LResult` and `LPre` carry strings, which name the origins of the
new obligations as well. The membership in a list of names, the inclusion of
two lists and the names of a formula are `memb` and `subset` of
`Logic/Formula.v` and `fnames` of `Refine/Env.v`, with their lemmas `memb_In`,
`subset_In` and `holds_assoc_agree`; they are not defined again here.
`theories/Oracle/Neq.v`, `theories/Oracle/Lemmas.v`
and `theories/Examples/Mult.v` take nothing else from the submodule: the
oracles over an oracle use `verdict`, `oracle_sound`, `valid` and `falsifies`
of `Logic/Obligation.v` as they are. Neither do `theories/Heap/Syntax.v`,
`theories/Heap/Eval.v`, `theories/Heap/Valuation.v` and
`theories/Examples/Pop.v`: the heap variant reads
formulas with `holds` and `pevalb`, and counter-models with `val_of_cmodel`,
of `Logic/Formula.v`.

Extraction (stage 10) puts the modules of both projects into one file. A test
on 02.12.2026 with `find_fun`, `prim` and `expr` defined in both `Syntax`
modules: Rocq renames the second copies (`find_fun0`, `prim0`, `expr0`) and the
result compiles, so the files keep their names.

## Ported files

| Here | Source | Changes |
|---|---|---|
| `theories/Model/MonoHTT.v` | `MonoHTT.v` at the root of this directory, written with the plan of lecture 10 (file of 26.11.2026) | the line of the header on the build |
| `theories/Model/ReadWrite.v` | the section `ReadWrite` of the check of 02.12.2026, made on a copy of `MonoHTT.v` with the section appended | the section verbatim; the header and the import of `MonoHTT` are new |
| `theories/Lang/Typing.v` | liquid-refinement-types `4f92ec0`, `theories/Lang/Typing.v` | the checker `ty_expr` with the cases `read`, `write` and the ghost arguments of a call, without `match`; `fresh_ok` takes the mode and Δ; `find_fun_in`, `find_fun_name`, `find_fun_self` verbatim on the new `prog`; `ty_prog_fun` and `ty_prog_nodup` merged into `ty_prog_parts`; `fresh_ok_inv` with the mode and Δ |
| `theories/Lang/Eval.v` | liquid-refinement-types `4f92ec0`, `theories/Lang/Eval.v` | `evalFuel` threads the state, with the cases `read` and `write`, without `match`; a call skips its ghost arguments; `eval_prim` without `nil` and `cons`, with `set` and `pop`; `run_fun` moved to the section `Interfaces` of `Contracts.v` |
| `theories/Lang/EvalFacts.v` | liquid-refinement-types `4f92ec0`, `theories/Lang/EvalFacts.v` | `evalFuel_mono` and `evalFuel_value_mono` with the state; `env_ok_cons`, `env_ok_fresh`, `eval_atom_typed`, `eval_atoms_typed`, `eval_atoms_fresh`, `eval_cond_typed` with the boolean `has_ty`; `bind_params_typed` over `vals_typed`; `eval_prim_typed` with the cases `set` and `pop`; `typed_answer` also asks an admissible final state and allows `SEmpty`; `eval_typed` with the cases `read` and `write`. New: `vals_typed_of_tys`, `swrite_typed`, `body_typed` |
| `theories/HoareTy/Spec.v` (primitives) | liquid-refinement-types `4f92ec0`, `theories/Refine/Spec.v`, `prim_params` and `prim_contract` | `+`, `−`, `length`, `get` verbatim; `nil` and `cons` dropped; `set` and `pop` new |
| `theories/HoareTy/Gen.v` | liquid-refinement-types `4f92ec0`, `theories/Refine/Gen.v` | the walk with the map μ of current names; the cases `read`, `write` new; a call instantiates the Hoare contract with its ghost arguments and the copies `r.y` of `modifies`; `return` substitutes μ and `old.x`; no `match`, no switch of the rule of calls |
| `theories/HoareTy/Index.v` | liquid-refinement-types `4f92ec0`, `theories/Refine/Wp.v` and `gen_flatten` of `Refine/Gen.v` | `windex` follows `gen` case by case; a call binds its copies by `walls`; the proof of `gen_flatten` as in lecture 9, with `flatten_walls` (both new, in `theories/Logic/Wpf.v`) |
| `theories/HoareTy/Check.v` | liquid-refinement-types `4f92ec0`, `theories/Refine/Check.v`, and `accepted_valid` of `theories/Refine/Sound.v` | the obligations of a body from the identity μ under `hc_pre` against `hc_post`; `check_prog` and `check_client` take the mode and Δ and also check `modifies` (`prog_ok`); no `_with` variants and no rule of calls; the client is checked by `ty_client`, over the state, in place of `client_ok`; `accepted_valid` split into `judge_valid` (in `theories/Logic/Valid.v`, with the conclusion `all_valid`), `check_prog_valid` and `check_client_valid` |
| `theories/HoareTy/Env.v` | liquid-refinement-types `4f92ec0`, `theories/Refine/Sound.v`, `prim_spec_sound` | the same proof on the boolean `has_ty`; the cases `set` and `pop` new, with `replace_nth_length` and `removelast_length` of `Lang/Eval.v`. `prim_facts` gathers `prim_params_sig`, `prim_params_nodup`, `prim_params_nu` and `prim_contract_ok` of the same file. The rest (stage 4) is new: the chains of bindings and `chain_hold`, the classes of names, the environments of a contract |
| `theories/HoareTy/Sound.v` | liquid-refinement-types `4f92ec0`, `theories/Refine/Sound.v`, the section `Guarantee` | the induction on fuel — `fun_ok`, `expr_ok`, `expr_ok_step`, `fun_ok_of_expr`, `guarantee` — with a state: an answer carries the final state, and `expr_ans` also says that the variables outside `modifies` are unchanged; the cases `read` and `write` new, no `match`; a call takes the values of its ghost arguments from the environment of the logic and binds the copies `r.y`. New: the environment of the logic beside ρ and its invariant `inv` (in lecture 9 the formulas are read in ρ itself), the hypotheses kept in every extension of it (`holds_in`), the reading of a postcondition at a return (`ret_view`). The theorems `fun_sound` and `client_sound` start from valid obligations, without the oracle: `check_prog_sound` and `check_client_sound` are their composition with `check_prog_valid` and `check_client_valid`, made in `theories/Contracts.v` |
| `theories/Oracle/Lemmas.v` (`lia_obligations`) | liquid-refinement-types `4f92ec0`, `theories/Examples/Append.v`, the tactic `lia_obligations` of `append_valid` | verbatim; it proves `mult_valid` of `theories/Examples/Mult.v`, from which `table_of` makes the entries of a table of lemmas |

## Adapted files

| Here | Source | Commit | Changes |
|---|---|---|---|
| `.gitignore` | liquid-refinement-types, `.gitignore` | `4f92ec0` | none |
| `Makefile`, `_CoqProject` | liquid-refinement-types, the same files | `4f92ec0` | the target `vendor` builds the submodule first; both prefixes `Liquid` and `Hoare` are mapped; `assumptions` imports `Hoare.Contracts`; `clean` leaves the submodule. The targets `extract`, `reference`, `demo`, `test`, `smt` and `check` as in lecture 9 (stage 10), the comments shortened |
| `extraction/Makefile`, `extraction/dune`, `extraction/dune-project`, `extraction/main.ml` | liquid-refinement-types, the same files | `4f92ec0` | both prefixes mapped in `COQFLAGS`; the extract is `generated/hoare.ml`, the libraries `hoare` and `hoare_pretty`, the expected output `lecture10.expected`; otherwise verbatim |
| `extraction/Extract.v` | liquid-refinement-types, `extraction/Extract.v` | `4f92ec0` | the header and the options verbatim; the list of exported names is new: the logic and the solver of lecture 9 and every module of lecture 10; new: `decimal` and `decimal_of` of `Lang/Names.v` mapped to the conversions of Zarith, their definitions exported under other names for `regress.ml` |
| `extraction/pretty.ml` | liquid-refinement-types, `extraction/pretty.ml` | `4f92ec0` | the printers of terms, formulas, obligations, certificates, counter-models, verdicts, wp and weakening verbatim, except that a comparison or a connective under `¬` is put in parentheses and an empty name in a label is not printed; new: WHILE commands and programs, ANF with `read`, `write` and ghost arguments, Hoare contracts, verdicts after the split of disequalities and with a table of lemmas, stores, `stuck` with its four reasons, triples and states of the heap |
| `extraction/demos.ml`, `extraction/regress.ml` | liquid-refinement-types, the same files | `4f92ec0` | the helpers `header`, `section`, `report`, `report_short`, `infer_report`, the comparison of the demonstrations with the expected output and the frame of the checks verbatim or nearly; the four demonstrations of lecture 10 and their checks are new |
| `reference/Makefile` | liquid-refinement-types, `reference/Makefile` | `4f92ec0` | the variables `EXTRACTED` and `REFERENCE_BUILT`, the targets and the flags of warnings as there; `liquid_native.ml` and `smt.ml` are compiled from the submodule into `_build/native`, never copied; the extract is `hoare.ml`; no `smttest` |
| `reference/bridge.ml`, `reference/diff.ml`, `reference/smtcheck.ml` | liquid-refinement-types, the same files | `4f92ec0` | the translation of terms and formulas and the comparison of verdicts by their evidence as there; new: the translation of labels, WHILE programs, programs with a state, contracts and triples of the heap, the comparisons of lecture 10, the list of the known divergences of the two solvers of lecture 9; the examples and the inputs of `Tests.v` are in `reference/examples.ml`, the frame of the checks in `reference/harness.ml` |
| `reference/harness.ml` | liquid-refinement-types, `reference/diff.ml` and `reference/smtcheck.ml` | `4f92ec0` | the frame of the checks of both (the counts, `check`, `natively`, `same_result`) as there, in one module; new: the kinds of verdicts as a variant, not strings, and printers of native values (formulas and labels by `smt.ml` of lecture 9) that show, for a comparison that fails, where the two values first differ, and printers by constructors for two values that print alike |

`reference/native_std.ml`, `reference/native_anf.ml`,
`reference/native_while.ml`, `reference/native_translate.ml`,
`reference/native_vc.ml`, `reference/native_oracle.ml` and
`reference/native_heap.ml`, the native reference, are new, written by hand
after the files of `theories/`; they use the logic and the solver of
`reference/liquid_native.ml` of the submodule, compiled as they are, and `reference/harness.ml`
(its printers) and `reference/smtcheck.ml` use `reference/smt.ml` of the submodule the same way.

## Taken as a pattern only

- liquid-refinement-types, `theories/Refine/Check.v` and `accepted_valid` of
  `theories/Refine/Sound.v`: `check_program` and `check_program_valid` of
  `theories/Vc/Check.v` follow `check_prog` and `check_prog_valid` of
  `theories/HoareTy/Check.v`, which are ported from them.
- liquid-refinement-types, `theories/Liquid/Template.v` and
  `theories/Liquid/Infer.v`: `theories/Infer/LoopTemplate.v` and
  `theories/Infer/Infer.v` follow `instantiate`, `infer` and
  `infer_checked`, over commands: a template names a loop `loop.j` in
  place of a function, the formal parameters of `κ` are the integer state
  variables, and the recheck is `check_program`. Their code is tied to the
  programs of lecture 9, so nothing but `hole` and `kdecls_ok` is imported.
- liquid-refinement-types, `theories/Examples/Sum.v`: the sum of
  `theories/Examples/Sum.v` here is its traversal of an array as a WHILE
  loop, with the invariant `0 ≤ i ∧ i ≤ n` of its `i_invariant` and its
  qualifiers `quals` and `quals_no_lower`; nothing is imported from it.
- liquid-refinement-types, `theories/Contracts.v`: the contracts as `Prop`
  definitions, proved ones followed by `..._holds`, checked by
  `make assumptions`. New here: the section `Interfaces`, which states the
  contracts across the stages before their functions exist.
