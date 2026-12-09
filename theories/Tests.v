(** * Tests

    Checks on concrete inputs, by computation.  Stage 1:

    - the checker, accepting and rejecting: [read] and [write] only of
      state variables, with their types; a state variable is no atom;
      the names bound by [let] are fresh and allowed by the mode; Δ
      declares distinct plain names of integers and arrays; [loop.j]
      names a function in translation mode only; the ghost arguments of a
      call match the ghost parameters of the callee, [old.y] only inside
      a procedure; in user mode no contract has ghost parameters; the
      pre- and postcondition of a client are scoped over Δ;
    - the evaluator: a call threads the state; [set] and [pop] are pure
      until [write]; [Stuck] on the bounds, on an empty array and on an
      absent variable; ghost arguments are skipped;
    - the embedding of lecture 9: on its examples without lists the two
      evaluators agree for every fuel up to a bound, and the state does
      not change; the example with lists does not embed.

    Stage 2:

    - the command of exercise 1, translated by hand: its obligations and
      its index (exercise 10), and the answers of the solver under the
      precondition [0 ≤ x], its wp, and under [true];
    - the body of [pop] against two contracts, and a client of it: the
      variables outside [modifies] keep their names across the call;
    - ghost arguments: [old.a] of the caller is its [a] on entry, [gh.a]
      is itself;
    - the scopes and sorts of the contracts, and [modifies];
    - the result of a call is a base of copies.

    Stage 3, algorithm 2 on programs assembled by hand:

    - [p] and [twice] behind their contracts: accepted; a weaker
      precondition of [twice] is refuted at the second call; an error of
      [modifies] or of scope rejects the program before any obligation;
    - [drain], recursive, and a client of it that keeps [x];
    - the procedure of a loop with a ghost parameter, in translation
      mode: the bound [len a ≤ len gh.a] on the value of [a] on entry to
      the enclosing procedure; with [old.a] in place of [gh.a] the
      contract is out of scope (decision 9);
    - a key [old.x] in an admissible state does not hide the value on
      entry: [return ()] behind {true} p {x = old.x} is accepted, and its
      postcondition holds after a run from a state with such a key.

    The milestone of agreement, algorithm 1 on its slice:

    - the numbering pass: the numbers run over the whole program, the
      procedures first, the index of a read before the read;
    - the read [x := a[0]; y := x − x]: its translation, its obligations
      with the one name [rd.0] for the result, accepted under
      [0 < len a] and refuted on the bound without it, with the verdicts
      of algorithm 2 on the translation;
    - [call p] with the body [pop a]: accepted behind
      {0 < len a} p {len a = len old.a − 1}; behind {⊤} p {⊤} the main
      triple passes [check_triple] and the program is rejected on the
      body;
    - rejections before any obligation: [x := z] with an undeclared [z]
      has no obligation and fails the check of the translation; an
      error of [modifies], where both algorithms agree.

    Stage 5, algorithm 1 on all commands:

    - exercise 1, [x := x + 1; if 0 < x then y := x else y := 0] against
      [1 ≤ y]: its obligations, one per branch, with the verdicts of the
      translation by hand of stage 2, also on its translation now;
    - [a[i] := t]: the goal of the bound, and the length kept;
    - the sum: R = [n = len a] from Known; accepted by [check_triple]
      under [n = len a], the bound of the read proved from I ∧ R ∧ i < n;
      without it the entry and the bound are refuted;
    - a procedure that drains [a] in a loop whose invariant mentions
      [old.a]: Known keeps [x = old.x] in R;
    - Known: the facts after [while i < i inv false do skip] end with
      [false], which is why its lemma is conditional; nested loops;
    - a read in a condition: the translation of
      [if a[0] = 0 then skip else skip] is typed and algorithm 1 has no
      obligation, but algorithm 2 refutes the bounds of [a[0]] and the
      run on an empty [a] is stuck; [source_ok], the admissibility the
      statements of Contracts.v assume, rejects it, and so does
      [check_program];
    - a call of a procedure of the translation: with an empty table,
      [call loop.0] after a loop is refuted by algorithm 1 and proved by
      algorithm 2, whose checker knows [loop.j]; [source_ok] checks the
      calls and the names of the table on the source table and rejects
      it, as it rejects a procedure of the table named [loop.5].

    Stage 6, the translation of loops:

    - exercise 1 side by side ([trace_of]): [wp] and the index of the
      translation, one obligation per branch on each side;
    - the sum: the procedure [loop.0] and its contract, the recursive
      call under the name of the loop; [check_program] accepts it under
      [n = len a]; algorithm 2 refutes the bound and the entry without
      it, as algorithm 1 does;
    - ghost parameters: [loop.0] of [drain] gets [gh.a] and [gh.x], the
      body of [drain] passes [old.a], [old.x], the recursive call its
      [gh]; accepted.  Nested loops in a procedure: the inner loop gets
      [gh.a] through its R and receives it from the outer one; a loop of
      the main command with [old.a] is rejected by [source_ok]: its
      invariant is out of its scope.  An invariant of a procedure that
      writes the name [gh.x] of the translation is rejected the same way,
      [x = old.x] in its place is accepted.

    Stage 7, the inference of invariants:

    - the unknown [κ(n, i, s)] at the head of the loop of the sum, and
      the obligations of algorithm 1 over it;
    - the second half of demonstration 1: [0 ≤ i ∧ i ≤ n] found from
      [true], with the removals of [i < n] and [i = 0] and their
      counter-models; the result is the program of the first half;
    - without [0 ≤ i] among the qualifiers the bound is refuted, with the
      fixed part [0 ≤ i] the rest suffices; without [n = len a], or
      without a template, the exit is refuted; an oracle without answers
      gives [Undecided];
    - the failures of the input before weakening; among them an unknown
      written in an invariant, which the solution would replace rather
      than keep as the fixed part.

    Stage 8, oracles over an oracle:

    - the split of disequalities: [a ≠ b, a = b ⊢ false] is [Unknown]
      for the solver and proved with two certificates once split; two
      disequalities give four parts; an obligation without them goes as
      it is;
    - the read of [if i = n then skip else x := a[i]]: in bounds by
      [i ≠ n] and [i ≤ n], [Unknown] for the solver, proved split;
      without [i ≤ n] refuted, with the counter-model of a part;
    - demonstration 3: the three obligations of the loop [x := x + m];
      the solver proves two and does not decide the preservation; with
      the table of [mult_valid] the program is accepted with exactly one
      mark of the lemma, also over the split; the short form of the plan
      is in no entry.

    Stage 9, the heap variant:

    - its checker: loops, calls, an assignment to an address name, [len]
      or [pop] of an integer, a read in a condition, names declared twice
      or reserved, formulas out of scope are rejected; an address name is
      an integer too;
    - its evaluator: two names at one address see one array, through
      [a[i] := t] and through [pop]; [SEmpty], [SAbsent];
    - demonstration 2 and exercise 11: the goal of [pop] and the three
      cases of [a]; with [a ≠ b] accepted over the split of
      Oracle/Neq.v, [Unknown] for the solver alone; without it refuted
      on the case [a = b], and the state of the counter-model runs into
      [Stuck (SBounds [] 0 0)]; the same check from [if a = b];
    - the bounds of the rule: 3² branches for two names; no congruence
      [a = c ⇒ len a = len c] outside [pop], whose counter-model is no
      state and runs normally.

    Stage 10, the test of compatibility: the programs of lecture 9
    without lists and its clients without free variables, embedded, get
    from algorithm 2 the obligations of its [gen], syntactically; the
    example with lists does not embed.  The extract has its own tests in
    extraction/regress.ml and reference/diff.ml. *)

From Stdlib Require Import String List Bool ZArith.
Import ListNotations.
From Liquid.Common Require Import Result.
From Liquid.Logic Require Import Formula Obligation.
From Liquid.Lang Require Import Typing(nu).
From Liquid.Refine Require Import Wp(wpf(..)).
From Liquid.Refine Require Import Check(accepted).
From Liquid.Solver Require Import Prove.
From Hoare.Lang Require Import Names Syntax Store Typing Eval Embed.
From Hoare.HoareTy Require Import Spec Gen Index Check.
From Hoare.While Require Import Syntax Mod Known Number Translate.
From Hoare.Vc Require Import Check.
From Liquid.Liquid Require Import Weaken(kdecl(..), kd_formals, wevent(..)).
From Liquid.Liquid Require Import Template(hole(..)).
From Hoare.Infer Require Import LoopTemplate Infer.
From Hoare.Oracle Require Import Neq Lemmas.
From Hoare.Heap Require Import Syntax Typing Eval Wp Check.
From Hoare.Examples Require Import ReadCall Trace Sum ProcLoop Mult Pop.
Require Liquid.Refine.Check.
Require Liquid.Examples.Inc Liquid.Examples.Bounded Liquid.Examples.Calls Liquid.Examples.Loop
  Liquid.Examples.Sum Liquid.Examples.Flags Liquid.Examples.Append.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(** ** Programs *)

Definition dA : senv := [("a", TyArr); ("x", TyInt)].

(** [p] drops the last element of [a]. *)
Definition pop_def : fundef :=
  mkFun "p" [] TyUnit (lread "t" "a" (lpop "u" "t" (lwrite "a" "u" (ERet AUnit)))).

(** [twice] calls [p] twice and returns the length of [a]. *)
Definition twice_def : fundef :=
  mkFun "twice" [] TyInt (lcall "r1" "p" [] (lcall "r2" "p" [] (lread "t" "a" (llength "n" "t" (ERet "n"))))).

Definition pp : prog := [pop_def; twice_def].

(** One function [f] without parameters. *)
Definition one (T : ty) (e : expr) : prog := [mkFun "f" [] T e].

(** ** The checker *)

Example typed_pp : typed_prog MUser dA [] pp = true.
Proof. vm_compute. reflexivity. Qed.

(** A state variable is no atom: it is reached by [read]. *)
Example state_not_atom : typed_prog MUser dA [] (one TyArr (ERet "a")) = false.
Proof. vm_compute. reflexivity. Qed.

(** [read] and [write] only of a state variable, with its type. *)
Example read_write :
  map (typed_prog MUser dA [])
    [one TyUnit (lread "t" "b" (ERet AUnit));
     one TyUnit (lwrite "b" (num 1) (ERet AUnit));
     one TyUnit (lwrite "a" (num 1) (ERet AUnit));
     one TyUnit (lwrite "x" (num 1) (ERet AUnit));
     one TyInt (lread "t" "a" (lget "y" "t" (num 0) (lwrite "x" "y" (ERet "y"))))]
  = [false; false; false; true; true].
Proof. vm_compute. reflexivity. Qed.

(** A name bound by [let] is fresh: not bound before in its scope, not a
    state variable; a parameter is not a state variable. *)
Example fresh_names :
  [typed_prog MUser dA [] (one TyUnit (lread "t" "a" (lread "t" "a" (ERet AUnit))));
   typed_prog MUser dA [] (one TyInt (lread "x" "x" (ERet "x")));
   typed_prog MUser dA [] [mkFun "f" [("x", TyInt)] TyInt (ERet "x")];
   typed_prog MUser dA [] [mkFun "f" [("y", TyInt)] TyInt (lread "y" "x" (ERet "y"))]]
  = [false; false; false; false].
Proof. vm_compute. reflexivity. Qed.

(** The names a [let] may bind in user mode and in translation mode:
    [old], [gh] and ν are reserved in both; [rd.N], [cl.N] and [tmp.N]
    only in translation mode; copies, [old.y], [gh.y] and [loop.j]
    never. *)
Definition bind_as (x : string) : prog := one TyInt (lread x "x" (ERet x)).

Example bind_modes :
  map (fun x => (typed_prog MUser dA [] (bind_as x), typed_prog MTrans dA [] (bind_as x)))
    ["y"; "old"; "gh"; nu; "rd.3"; "cl.1"; "tmp.0"; "r.x"; "old.x"; "gh.x"; "loop.0"; "a.b.c"]
  = [(true, true); (false, false); (false, false); (false, false);
     (false, true); (false, true); (false, true);
     (false, false); (false, false); (false, false); (false, false); (false, false)].
Proof. vm_compute. reflexivity. Qed.

(** Δ declares distinct plain names, not reserved, of integers and
    arrays. *)
Example delta_ok_cases :
  map (fun Δ => typed_prog MUser Δ [] [])
    [[("b", TyBool)]; [("a.b", TyInt)]; [("a", TyInt); ("a", TyArr)]; [("old", TyInt)]; [("7", TyInt)];
     [("a", TyArr); ("x", TyInt)]]
  = [false; false; false; false; false; true].
Proof. vm_compute. reflexivity. Qed.

(** [loop.j] names a function in translation mode only; a dotted name of
    another form never. *)
Example loop_names :
  map (fun f => (typed_prog MUser dA [] [mkFun f [] TyUnit (ERet AUnit)],
                 typed_prog MTrans dA [] [mkFun f [] TyUnit (ERet AUnit)]))
    ["f"; "loop.0"; "cl.0"; "old"]
  = [(true, true); (false, true); (false, false); (false, false)].
Proof. vm_compute. reflexivity. Qed.

(** *** Ghost parameters and arguments *)

Definition hc_gh (G : list (string * ty)) : hcontract := mkHC G [] ftrue [].

Definition loop0 : fundef := mkFun "loop.0" [] TyUnit (ERet AUnit).

Definition caller (f : string) (gs : list garg) : fundef :=
  mkFun f [] TyUnit (ECall "cl.0" "loop.0" [] gs (ERet AUnit)).

Definition sp_gh : hspec := [("loop.0", hc_gh [("gh.a", TyArr)]); ("loop.1", hc_gh [("gh.a", TyArr)])].

(** The ghost arguments match the ghost parameters of the callee in
    number and type: [old.y] of the procedure itself, or its own ghost
    parameter [gh.y].  Any other name is no ghost argument by its type
    ([garg]). *)
Example ghost_args :
  map (fun d => typed_prog MTrans dA sp_gh [loop0; d])
    [caller "f" [GOld "a"]; caller "f" []; caller "f" [GOld "a"; GOld "a"]; caller "f" [GOld "x"];
     caller "f" [GGh "a"]; caller "loop.1" [GGh "a"]; caller "loop.1" [GOld "a"]]
  = [true; false; false; false; false; true; true].
Proof. vm_compute. reflexivity. Qed.

(** [old.y] is no argument outside a procedure. *)
Example ghost_client :
  typed_client MTrans dA sp_gh [loop0] (mkClient [] (ECall "cl.0" "loop.0" [] [GOld "a"] (ERet AUnit)) ftrue)
  = false.
Proof. vm_compute. reflexivity. Qed.

(** Ghost parameters are distinct names [gh.y] of the type of [y]. *)
Example ghost_params :
  map (fun G => typed_prog MTrans dA [("loop.0", hc_gh G)] [loop0])
    [[("gh.a", TyArr)]; [("gh.a", TyInt)]; [("gh.b", TyInt)]; [("old.a", TyArr)];
     [("gh.a", TyArr); ("gh.a", TyArr)]]
  = [true; false; false; false; false].
Proof. vm_compute. reflexivity. Qed.

(** In user mode no contract has ghost parameters. *)
Example user_no_ghosts : typed_prog MUser dA [("p", hc_gh [("gh.a", TyArr)])] pp = false.
Proof. vm_compute. reflexivity. Qed.

(** *** Clients *)

Definition cl_twice (post : formula) : client :=
  mkClient [FLe (TConst 0) (TVar "x")] (lcall "r" "twice" [] (ERet "r")) post.

(** The pre- and postcondition of a client are over Δ. *)
Example client_scope :
  map (fun q => typed_client MUser dA [] pp (cl_twice q))
    [FLe (TConst 0) (TVar "x"); FLe (TConst 0) (TLen "a"); FLe (TConst 0) (TVar "y"); FLe (TConst 0) (TVar "a")]
  = [true; true; false; false].
Proof. vm_compute. reflexivity. Qed.

(** ** The evaluator *)

Definition σ0 : store := [("a", VArr [1; 2; 3]); ("x", VInt 0)].

(** A call threads the state: [twice] shortens [a] twice. *)
Example run_twice :
  evalFuel 10 pp σ0 [] (lcall "r" "twice" [] (ERet "r")) = Value (VInt 1) [("a", VArr [1]); ("x", VInt 0)].
Proof. reflexivity. Qed.

Example run_twice_timeout : evalFuel 6 pp σ0 [] (lcall "r" "twice" [] (ERet "r")) = Timeout.
Proof. reflexivity. Qed.

(** [set] returns a new array; only [write] stores it. *)
Example run_set :
  [evalFuel 10 [] σ0 [] (lread "t" "a" (lset "u" "t" (num 0) (num 7) (ERet AUnit)));
   evalFuel 10 [] σ0 [] (lread "t" "a" (lset "u" "t" (num 0) (num 7) (lwrite "a" "u" (ERet AUnit))))]
  = [Value VUnit σ0; Value VUnit [("a", VArr [7; 2; 3]); ("x", VInt 0)]].
Proof. reflexivity. Qed.

(** Stuck: [set] out of bounds, [pop] of an empty array, an absent
    variable (in a state that is not admissible). *)
Example run_stuck :
  [evalFuel 10 [] σ0 [] (lread "t" "a" (lset "u" "t" (num 3) (num 7) (ERet "u")));
   evalFuel 10 pp [("a", VArr []); ("x", VInt 0)] [] (lcall "r" "p" [] (ERet "r"));
   evalFuel 10 pp [("x", VInt 0)] [] (lcall "r" "p" [] (ERet "r"))]
  = [Stuck (SBounds [1; 2; 3] 3 3); Stuck SEmpty; Stuck (SAbsent "a")].
Proof. reflexivity. Qed.

(** Ghost arguments are not run. *)
Example run_ghosts_skipped :
  evalFuel 10 pp σ0 [] (ECall "r" "p" [] [GOld "a"; GGh "x"] (ERet "r"))
  = evalFuel 10 pp σ0 [] (lcall "r" "p" [] (ERet "r")).
Proof. reflexivity. Qed.

(** ** The embedding of lecture 9 *)

Definition body9 (c : Liquid.Refine.Check.client) : L.expr := Liquid.Refine.Check.cl_expr c.

Definition call_sum : L.expr := L.ECall "s" "sum" [AVar "b"] (L.ERet (AVar "s")).

Definition ρ_sum : env := [("b", VArr [1; 2; 3])].

(** The runs agree for every fuel below the bound, the state [σ0]
    unchanged. *)
Example embed_agree :
  [agree_upto 10 Inc.inc_prog σ0 [] (body9 Inc.client_inc0);
   agree_upto 10 Bounded.bounded σ0 [] (body9 Bounded.client_f1);
   agree_upto 10 Bounded.bounded3 σ0 [] (body9 Bounded.client_f2);
   agree_upto 10 Bounded.bounded σ0 [] (body9 Calls.client_twice);
   agree_upto 20 Loop.loop_prog σ0 [("a", VArr [1])] (body9 Loop.client_loop);
   agree_upto 40 Liquid.Examples.Sum.sum_prog σ0 ρ_sum call_sum;
   agree_upto 40 Liquid.Examples.Sum.sum_prog_le σ0 ρ_sum call_sum;
   agree_upto 10 Flags.flags_prog σ0 [] (body9 Flags.client_yes);
   agree_upto 10 Flags.flags_prog σ0 [] (body9 Flags.client_yes0);
   agree_upto 10 Flags.flags_prog σ0 [] (body9 Flags.client_choose);
   agree_upto 10 Flags.flags_prog σ0 [] (body9 Flags.client_choose_false);
   agree_upto 10 Flags.flags_prog σ0 [("b", VBool true)] (body9 Flags.client_branch);
   agree_upto 10 Flags.flags_prog σ0 [("b", VBool false)] (body9 Flags.client_branch)]
  = repeat true 13.
Proof. vm_compute. reflexivity. Qed.

(** What they agree on: the sum, the bounds of [get] with [≤] in place of
    [<], a call that never returns. *)
Example embed_answers :
  [run_embedded 40 Liquid.Examples.Sum.sum_prog σ0 ρ_sum call_sum;
   run_embedded 40 Liquid.Examples.Sum.sum_prog_le σ0 ρ_sum call_sum;
   run_embedded 40 Loop.loop_prog σ0 [("a", VArr [1])] (body9 Loop.client_loop)]
  = [Some (Value (VInt 6) σ0); Some (Stuck (SBounds [1; 2; 3] 3 3)); Some Timeout].
Proof. vm_compute. reflexivity. Qed.

(** Lists do not embed. *)
Example embed_lists : embed_prog Append.append_prog = None.
Proof. vm_compute. reflexivity. Qed.

(** * Stage 2 *)

Definition kinds (obs : list obligation) : list string :=
  map (fun ob => match prove ob with Proved _ => "Proved" | Refuted _ => "Refuted" | Unknown _ => "Unknown" end) obs.

(** ** Exercise 1, translated by hand

    [x := x + 1; if x > 0 then y := x else y := 0] against [y ≥ 1]; Δ,
    the pre- and postcondition are those of Examples/Trace.v. *)

Definition ex1 : expr :=
  lread "t0" "x" (ladd "t1" "t0" (num 1) (lwrite "x" "t1"
    (lread "t2" "x" (ifc CLt (num 0) "t2"
       (lread "t3" "x" (lwrite "y" "t3" (ERet AUnit)))
       (lwrite "y" (num 0) (ERet AUnit)))))).

Example ex1_typed : typed_client MUser dXY [] [] (mkClient [ex1_pre] ex1 ex1_post) = true.
Proof. vm_compute. reflexivity. Qed.

Definition ex1_obs (φ : list formula) : list obligation := gen [] [] dXY "client" [] [] φ ex1 ex1_post.

(** One obligation per branch.  The reads of [x] name its current
    value [t1]; the write of [0] puts a constant in the goal. *)
Example ex1_obligations :
  ex1_obs [ex1_pre] =
  [mkOb (LResult "client")
     [ex1_pre; FEq (TVar "t0") (TVar "x"); FEq (TVar "t1") (TAdd (TVar "t0") (TConst 1));
      FEq (TVar "t2") (TVar "t1"); FLt (TConst 0) (TVar "t2"); FEq (TVar "t3") (TVar "t1")]
     (FLe (TConst 1) (TVar "t3"));
   mkOb (LResult "client")
     [ex1_pre; FEq (TVar "t0") (TVar "x"); FEq (TVar "t1") (TAdd (TVar "t0") (TConst 1));
      FEq (TVar "t2") (TVar "t1"); FNot (FLt (TConst 0) (TVar "t2"))]
     (FLe (TConst 1) (TConst 0))].
Proof. vm_compute. reflexivity. Qed.

(** Under its wp both are proved; under [true] the branch [else] is
    refuted. *)
Example ex1_verdicts : (kinds (ex1_obs [ex1_pre]), kinds (ex1_obs [])) = (["Proved"; "Proved"], ["Proved"; "Refuted"]).
Proof. vm_compute. reflexivity. Qed.

(** Exercise 10: the index of the translation.  [read] is [∀r. r = μ(x) ⇒ …],
    [let] is [bind], [write] leaves no trace but the current name. *)
Example ex1_index :
  windex [] [] dXY "client" [] [] ex1 ex1_post =
  WAll "t0" (WImp (FEq (TVar "t0") (TVar "x"))
   (WAnd (WGoal (LPre "client" "+" "t1") ftrue)
    (WAll "t1" (WImp (FEq (TVar "t1") (TAdd (TVar "t0") (TConst 1)))
     (WAll "t2" (WImp (FEq (TVar "t2") (TVar "t1"))
      (WAnd (WImp (FLt (TConst 0) (TVar "t2"))
              (WAll "t3" (WImp (FEq (TVar "t3") (TVar "t1"))
                (WGoal (LResult "client") (FLe (TConst 1) (TVar "t3"))))))
            (WImp (FNot (FLt (TConst 0) (TVar "t2")))
              (WGoal (LResult "client") (FLe (TConst 1) (TConst 0))))))))))).
Proof. vm_compute. reflexivity. Qed.

(** ** [pop] behind a contract *)

(** {0 < len a} p {len a = len old.a − 1}, modifies {a}. *)
Definition c_pop : hcontract :=
  mkHC [] [FLt (TConst 0) (TLen "a")] (FEq (TLen "a") (TSub (TLen "old.a") (TConst 1))) ["a"].

Definition c_true (X : list string) : hcontract := mkHC [] [] ftrue X.

Definition body_obs (Sp : hspec) (fd : fundef) : list obligation :=
  let c := hcontract_of Sp (fd_name fd) in
  gen pp Sp dA (fd_name fd) (fd_params fd) [] (hc_pre c) (fd_body fd) (hc_post c).

Example pop_obligations :
  body_obs [("p", c_pop)] pop_def =
  [mkOb (LPre "p" "pop" "u") [FLt (TConst 0) (TLen "a"); FEq (TLen "t") (TLen "a")] (FLt (TConst 0) (TLen "t"));
   mkOb (LResult "p")
     [FLt (TConst 0) (TLen "a"); FEq (TLen "t") (TLen "a"); FEq (TLen "u") (TSub (TLen "t") (TConst 1))]
     (FEq (TLen "u") (TSub (TLen "a") (TConst 1)))].
Proof. vm_compute. reflexivity. Qed.

(** Accepted with its contract; with {⊤} p {⊤} the body is refuted on
    the precondition of [pop]. *)
Example pop_verdicts :
  (kinds (body_obs [("p", c_pop)] pop_def), kinds (body_obs [("p", c_true ["a"])] pop_def))
  = (["Proved"; "Proved"], ["Refuted"]).
Proof. vm_compute. reflexivity. Qed.

(** A client of [p]: [x] is outside [modifies] and keeps its name across
    the call, [a] becomes the copy [r.a]. *)
Definition client_p_pre : list formula := [FLe (TConst 1) (TLen "a"); FEq (TVar "x") (TConst 5)].
Definition client_p_post : formula := FAnd (FLe (TConst 0) (TLen "a")) (FEq (TVar "x") (TConst 5)).

Definition client_p_obs (c : hcontract) : list obligation :=
  gen pp [("p", c)] dA "client" [] [] client_p_pre (lcall "r" "p" [] (ERet AUnit)) client_p_post.

Example client_p_obligations :
  client_p_obs c_pop =
  [mkOb (LPre "client" "p" "r") client_p_pre (FLt (TConst 0) (TLen "a"));
   mkOb (LResult "client") (client_p_pre ++ [FEq (TLen "r.a") (TSub (TLen "a") (TConst 1))])
     (FAnd (FLe (TConst 0) (TLen "r.a")) (FEq (TVar "x") (TConst 5)))].
Proof. vm_compute. reflexivity. Qed.

(** With [x] in [modifies], [x = 5] is lost after the call. *)
Example client_p_verdicts :
  (kinds (client_p_obs c_pop),
   kinds (client_p_obs (mkHC [] (hc_pre c_pop) (hc_post c_pop) ["a"; "x"])))
  = (["Proved"; "Proved"], ["Proved"; "Refuted"]).
Proof. vm_compute. reflexivity. Qed.

(** ** Ghost arguments *)

(** The procedure of a loop with the ghost parameter [gh.a] and the
    precondition [len a = len gh.a]. *)
Definition sp_loop : hspec :=
  [("loop.0", mkHC [("gh.a", TyArr)] [FEq (TLen "a") (TLen "gh.a")] ftrue []);
   ("loop.1", mkHC [("gh.a", TyArr)] [] ftrue ["a"]);
   ("f", mkHC [] [FLt (TConst 0) (TLen "a")] ftrue ["a"])].

(** [f] pops [a] and calls [loop.0] with [old.a]; [loop.1] calls it with
    its own [gh.a]. *)
Definition ghost_caller (f : string) (g : garg) : fundef :=
  mkFun f [] TyUnit (lread "t" "a" (lpop "u" "t" (lwrite "a" "u" (ECall "cl.0" "loop.0" [] [g] (ERet AUnit))))).

Definition ghost_prog : prog := [loop0; ghost_caller "f" (GOld "a"); ghost_caller "loop.1" (GGh "a")].

Example ghost_prog_typed : typed_prog MTrans dA sp_loop ghost_prog = true.
Proof. vm_compute. reflexivity. Qed.

(** The precondition of [loop.0] at the call: [len a] is the current [u],
    [len gh.a] the value of [a] on entry to [f], or [gh.a] of [loop.1]. *)
Example ghost_goals :
  map (fun fd => map ob_goal (gen ghost_prog sp_loop dA (fd_name fd) [] []
                                (hc_pre (hcontract_of sp_loop (fd_name fd))) (fd_body fd) ftrue))
      [ghost_caller "f" (GOld "a"); ghost_caller "loop.1" (GGh "a")]
  = [[FLt (TConst 0) (TLen "t"); FEq (TLen "u") (TLen "a")];
     [FLt (TConst 0) (TLen "t"); FEq (TLen "u") (TLen "gh.a")]].
Proof. vm_compute. reflexivity. Qed.

(** ** Scopes and sorts of the contracts *)

Example spec_cases :
  map (fun Sp => spec_ok dA Sp pp)
    [[("p", c_pop)];
     [];
     [("p", mkHC [] [FLt (TConst 0) (TLen "old.a")] ftrue ["a"])];
     [("p", mkHC [] [] (FEq (TVar "x") (TVar "old.x")) ["a"])];
     [("p", mkHC [] [] ftrue ["b"])];
     [("q", c_true [])];
     [("p", c_pop); ("p", c_pop)];
     [("p", mkHC [] [FLe (TConst 0) (TVar "a")] ftrue [])];
     [("twice", mkHC [] [] (FLe (TConst 0) (TVar nu)) [])];
     [("p", mkHC [] [] (FLe (TConst 0) (TVar "y")) [])]]
  = [true; true; false; true; false; false; false; false; true; false].
Proof. vm_compute. reflexivity. Qed.

(** Ghost parameters are in the scope of their contract. *)
Example spec_ghosts : spec_ok dA sp_loop ghost_prog = true.
Proof. vm_compute. reflexivity. Qed.

(** ** [modifies] *)

Example mods_cases :
  map (fun Sp => mods_ok Sp pp)
    [[("p", c_true ["a"]); ("twice", c_true ["a"])];
     [("p", c_true []); ("twice", c_true ["a"])];
     [("p", c_true ["a"]); ("twice", c_true [])];
     [("p", c_true ["a"]); ("twice", c_true ["x"])];
     [("p", c_true ["a"]); ("twice", c_true ["x"; "a"])]]
  = [true; false; false; false; true].
Proof. vm_compute. reflexivity. Qed.

(** ** The result of a call names its copies *)

Example call_result_names :
  map (fun x => typed_prog MTrans dA [] [pop_def; mkFun "f" [] TyUnit (ECall x "p" [] [] (ERet AUnit))])
    ["r"; "cl.0"; "tmp.0"; "rd.0"]
  = [true; true; false; false].
Proof. vm_compute. reflexivity. Qed.

(** * Stage 3 *)

Definition verdicts {C} (r : result string (list (obligation * verdict C))) : result string (list string) :=
  match r with
  | Ok l => Ok (map (fun p => match snd p with Proved _ => "Proved" | Refuted _ => "Refuted" | Unknown _ => "Unknown" end) l)
  | Err e => Err e
  end.

(** ** [p] and [twice] *)

(** {2 ≤ len a} twice {ν = len a ∧ len a = len old.a − 2}, modifies {a}. *)
Definition c_twice (lo : Z) : hcontract :=
  mkHC [] [FLe (TConst lo) (TLen "a")]
       (FAnd (FEq (TVar nu) (TLen "a")) (FEq (TLen "a") (TSub (TLen "old.a") (TConst 2)))) ["a"].

Definition sp_pp (lo : Z) : hspec := [("p", c_pop); ("twice", c_twice lo)].

Example check_pp : accepted (check_prog prove MUser dA (sp_pp 2) pp) = true.
Proof. vm_compute. reflexivity. Qed.

(** Two obligations of [p], three of [twice]: the precondition of [p] at
    each call and the result.  From [1 ≤ len a] the second call is
    refuted. *)
Example check_pp_verdicts :
  (verdicts (check_prog prove MUser dA (sp_pp 2) pp), verdicts (check_prog prove MUser dA (sp_pp 1) pp))
  = (Ok ["Proved"; "Proved"; "Proved"; "Proved"; "Proved"],
     Ok ["Proved"; "Proved"; "Proved"; "Refuted"; "Proved"]).
Proof. vm_compute. reflexivity. Qed.

(** Rejected before any obligation: [twice] calls [p] outside its
    [modifies]; the postcondition of [twice] mentions [y]. *)
Example check_pp_errors :
  [verdicts (check_prog prove MUser dA [("p", c_pop); ("twice", mkHC [] [] ftrue [])] pp);
   verdicts (check_prog prove MUser dA [("p", c_pop); ("twice", mkHC [] [] (FEq (TVar "y") (TConst 0)) ["a"])] pp)]
  = [Err "modifies"; Err "the contracts: scope or sorts"].
Proof. vm_compute. reflexivity. Qed.

(** ** Recursion: [drain] *)

(** [drain] pops [a] until it is empty; {⊤} drain {len a = 0},
    modifies {a}. *)
Definition drain_def : fundef :=
  mkFun "drain" [] TyUnit
    (lread "t" "a" (llength "n" "t"
      (ifc CLt (num 0) "n" (lpop "u" "t" (lwrite "a" "u" (lcall "r" "drain" [] (ERet AUnit)))) (ERet AUnit)))).

Definition sp_drain : hspec := [("drain", mkHC [] [] (FEq (TLen "a") (TConst 0)) ["a"])].

Definition cl_drain : client :=
  mkClient [FEq (TVar "x") (TConst 5)] (lcall "r" "drain" [] (ERet AUnit))
           (FAnd (FEq (TLen "a") (TConst 0)) (FEq (TVar "x") (TConst 5))).

(** The precondition of [pop], the result in each branch; the client:
    the result, [x] untouched. *)
Example check_drain :
  (verdicts (check_prog prove MUser dA sp_drain [drain_def]),
   verdicts (check_client prove MUser dA sp_drain [drain_def] cl_drain))
  = (Ok ["Proved"; "Proved"; "Proved"], Ok ["Proved"]).
Proof. vm_compute. reflexivity. Qed.

(** A run of the client. *)
Example run_drain :
  evalFuel 30 [drain_def] [("a", VArr [1; 2; 3]); ("x", VInt 5)] [] (cl_body cl_drain)
  = Value VUnit [("a", VArr []); ("x", VInt 5)].
Proof. reflexivity. Qed.

(** ** A loop procedure with a ghost parameter *)

(** [loop.0] drains [a], as the translation of [while 0 < len a do pop a]
    would; [f] calls it with [old.a] for [gh.a].  The precondition and
    postcondition of [loop.0] bound [len a] by the value on entry to [f]. *)
Definition loop0_def : fundef :=
  mkFun "loop.0" [] TyUnit
    (lread "t" "a" (llength "n" "t"
      (ifc CLt (num 0) "n"
         (lpop "u" "t" (lwrite "a" "u" (ECall "cl.1" "loop.0" [] [GGh "a"] (ERet AUnit))))
         (ERet AUnit)))).

Definition f_def : fundef := mkFun "f" [] TyUnit (ECall "cl.0" "loop.0" [] [GOld "a"] (ERet AUnit)).

Definition bound (g : string) : formula := FLe (TLen "a") (TLen g).

Definition sp_ghost (g : string) : hspec :=
  [("loop.0", mkHC [("gh.a", TyArr)] [bound g] (bound g) ["a"]);
   ("f", mkHC [] [] (bound "old.a") ["a"])].

(** [loop.0]: the precondition of [pop] and of the recursive call, the
    result in each branch; [f]: the precondition of [loop.0], the
    result. *)
Example check_ghost :
  verdicts (check_prog prove MTrans dA (sp_ghost "gh.a") [loop0_def; f_def])
  = Ok ["Proved"; "Proved"; "Proved"; "Proved"; "Proved"; "Proved"].
Proof. vm_compute. reflexivity. Qed.

(** In user mode [loop.0] is no name of a procedure; with [old.a] in its
    contract the procedure of the loop would speak of a value it does
    not have. *)
Example check_ghost_errors :
  [verdicts (check_prog prove MUser dA (sp_ghost "gh.a") [loop0_def; f_def]);
   verdicts (check_prog prove MTrans dA (sp_ghost "old.a") [loop0_def; f_def])]
  = [Err "function names"; Err "the contracts: scope or sorts"].
Proof. vm_compute. reflexivity. Qed.

Example run_ghost :
  evalFuel 30 [loop0_def; f_def] σ0 [] (lcall "r" "f" [] (ERet AUnit)) = Value VUnit [("a", VArr []); ("x", VInt 0)].
Proof. reflexivity. Qed.

(** ** A key [old.x] in the state

    An admissible state may hold keys outside Δ, [old.x] among them.
    [return ()] behind {true} p {x = old.x} is accepted and returns the
    state it is given; its postcondition reads [old.x] from the state on
    entry, not from that key of the final state. *)
Definition c_same_x : hcontract := mkHC [] [] (FEq (TVar "x") (TVar "old.x")) [].
Definition ret_def : fundef := mkFun "p" [] TyUnit (ERet AUnit).
Definition σ_old : store := [("x", VInt 0); ("old.x", VInt 1)].

Example extra_old_accepted :
  accepted (check_prog prove MUser [("x", TyInt)] [("p", c_same_x)] [ret_def]) = true.
Proof. vm_compute. reflexivity. Qed.

Example extra_old_post :
  match evalFuel 1 [ret_def] σ_old [] (fd_body ret_def) with
  | Value v σ' => post_holds c_same_x [] [] [] v σ_old σ'
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

(** * The milestone of agreement *)

(** ** Numbering *)

Definition num_demo : wprog :=
  mkWProg read_delta
    [mkProc "q" [] ftrue ["x"] (CAssign "x" (WGet "" "a" (WGet "" "a" (WNum 0))))]
    [] (CSeq (CCall "" "q") (CSeq (CAssign "y" (WGet "" "a" (WNum 1))) (CCall "" "q"))) ftrue.

Example number_names :
  number num_demo =
  mkWProg read_delta
    [mkProc "q" [] ftrue ["x"] (CAssign "x" (WGet "rd.1" "a" (WGet "rd.0" "a" (WNum 0))))]
    [] (CSeq (CCall "cl.0" "q") (CSeq (CAssign "y" (WGet "rd.2" "a" (WNum 1))) (CCall "cl.1" "q"))) ftrue.
Proof. vm_compute. reflexivity. Qed.

(** ** The read *)

Definition read_pre : list formula := [FLt (TConst 0) (TLen "a")].
Definition read_post : formula := FEq (TVar "y") (TConst 0).

Example read_translation :
  translate (number (read_prog read_pre read_post)) =
  ([], [],
   mkClient read_pre
     (lread "tmp.0" "a" (lget "rd.0" "tmp.0" (num 0) (lwrite "x" "rd.0"
       (lread "tmp.1" "x" (lread "tmp.2" "x" (lsub "tmp.3" "tmp.1" "tmp.2"
         (lwrite "y" "tmp.3" (ERet AUnit))))))))
     read_post).
Proof. vm_compute. reflexivity. Qed.

(** Both uses of [x] denote the one result [rd.0]: the goal is
    [rd.0 − rd.0 = 0], not [r₁ − r₂ = 0]. *)
Example read_obligations :
  vc_obligations (number (read_prog read_pre read_post)) =
  [mkOb (LPre "client" "get" "rd.0") read_pre (FAnd (FLe (TConst 0) (TConst 0)) (FLt (TConst 0) (TLen "a")));
   mkOb (LResult "client") read_pre (FEq (TSub (TVar "rd.0") (TVar "rd.0")) (TConst 0))].
Proof. vm_compute. reflexivity. Qed.

(** Algorithm 1, and algorithm 2 on the translation. *)
Example read_verdicts :
  [verdicts (check_program prove (read_prog read_pre read_post));
   verdicts (check_program prove (read_prog [] read_post));
   verdicts (let '(Sp, P, cl) := translate (number (read_prog read_pre read_post)) in
             check_client prove MTrans read_delta Sp P cl)]
  = [Ok ["Proved"; "Proved"]; Ok ["Refuted"; "Proved"]; Ok ["Proved"; "Proved"]].
Proof. vm_compute. reflexivity. Qed.

(** ** The call *)

Example call_pop_verdicts :
  verdicts (check_program prove (call_prog p_pop [FEq (TLen "a") (TConst 2)] (FEq (TLen "a") (TConst 1))))
  = Ok ["Proved"; "Proved"; "Proved"; "Proved"].
Proof. vm_compute. reflexivity. Qed.

(** Behind {⊤} p {⊤} the main triple is proved, the body of [p] is not:
    the contract is a promise that only [check_procs] checks. *)
Definition call_true : wprog := call_prog p_true [] (FLe (TConst 0) (TLen "a")).

Example call_true_verdicts :
  (map (fun p => kinds [fst p]) (check_triple prove call_true),
   map (fun p => kinds [fst p]) (check_procs prove call_true),
   verdicts (check_program prove call_true))
  = ([["Proved"]], [["Refuted"]], Ok ["Refuted"; "Proved"]).
Proof. vm_compute. reflexivity. Qed.

Example call_true_label :
  map (fun p => ob_label (fst p)) (check_procs prove call_true) = [LPre "p" "pop" "a"].
Proof. vm_compute. reflexivity. Qed.

(** ** Rejections *)

(** [x := z], [z] undeclared, against [true]: no obligation, and the
    check of the translation fails on the read of [z]. *)
Definition undeclared : wprog := mkWProg [("x", TyInt)] [] [] (CAssign "x" (WVar "z")) ftrue.

Example undeclared_rejected :
  (vc_obligations (number undeclared), verdicts (check_program prove undeclared))
  = ([], Err "not a state variable: z").
Proof. vm_compute. reflexivity. Qed.

(** [pop a] in a procedure that modifies nothing: rejected by both
    checks of [modifies]. *)
Definition bad_mod : wprog :=
  mkWProg call_delta [mkProc "p" [] ftrue [] (CPop "a")] [] (CCall "" "p") ftrue.

Example bad_mod_rejected :
  (vc_mods_ok (number bad_mod),
   let '(Sp, P, _) := translate (number bad_mod) in mods_ok Sp P,
   verdicts (check_program prove bad_mod))
  = (false, false, Err "modifies").
Proof. vm_compute. reflexivity. Qed.

(** * Stage 5 *)

(** ** Exercise 1 (Examples/Trace.v) *)

(** [wp] substitutes [x + 1] for [x] in both branches. *)
Example ex1_wp_obligations :
  vc_obligations (number (ex1_prog [ex1_pre])) =
  [mkOb (LResult "client") [ex1_pre; FLt (TConst 0) (TAdd (TVar "x") (TConst 1))]
     (FLe (TConst 1) (TAdd (TVar "x") (TConst 1)));
   mkOb (LResult "client") [ex1_pre; FNot (FLt (TConst 0) (TAdd (TVar "x") (TConst 1)))]
     (FLe (TConst 1) (TConst 0))].
Proof. vm_compute. reflexivity. Qed.

(** The verdicts of algorithm 1, of algorithm 2 on the translation by
    hand of stage 2 and on the translation, under [0 ≤ x] and under
    [true]. *)
Definition ex1_client_kinds (φ : list formula) : list string :=
  let '(Sp, P, cl) := translate (number (ex1_prog φ)) in kinds (client_obligations dXY Sp P cl).

Example ex1_both :
  [kinds (vc_obligations (number (ex1_prog [ex1_pre]))); kinds (ex1_obs [ex1_pre]); ex1_client_kinds [ex1_pre];
   kinds (vc_obligations (number (ex1_prog []))); kinds (ex1_obs []); ex1_client_kinds []]
  = [["Proved"; "Proved"]; ["Proved"; "Proved"]; ["Proved"; "Proved"];
     ["Proved"; "Refuted"]; ["Proved"; "Refuted"]; ["Proved"; "Refuted"]].
Proof. vm_compute. reflexivity. Qed.

Example ex1_accepted : verdicts (check_program prove (ex1_prog [ex1_pre])) = Ok ["Proved"; "Proved"].
Proof. vm_compute. reflexivity. Qed.

(** ** [a[i] := t] *)

Definition dAI : senv := [("a", TyArr); ("i", TyInt)].

(** [a[i] := 5; pop a] against [len a = 0]: the bound of the write, and
    [pop] sees the length the write kept. *)
Definition set_prog (φ : list formula) : wprog :=
  mkWProg dAI [] φ (CSeq (CSet "a" (WVar "i") (WNum 5)) (CPop "a")) (FEq (TLen "a") (TConst 0)).

Definition set_pre : list formula :=
  [FLe (TConst 0) (TVar "i"); FLt (TVar "i") (TLen "a"); FEq (TLen "a") (TConst 1)].

Example set_obligations :
  vc_obligations (number (set_prog set_pre)) =
  [mkOb (LPre "client" "set" "a") set_pre (FAnd (FLe (TConst 0) (TVar "i")) (FLt (TVar "i") (TLen "a")));
   mkOb (LPre "client" "pop" "a") set_pre (FLt (TConst 0) (TLen "a"));
   mkOb (LResult "client") set_pre (FEq (TSub (TLen "a") (TConst 1)) (TConst 0))].
Proof. vm_compute. reflexivity. Qed.

Example set_verdicts :
  [verdicts (check_program prove (set_prog set_pre)); verdicts (check_program prove (set_prog []))]
  = [Ok ["Proved"; "Proved"; "Proved"]; Ok ["Refuted"; "Refuted"; "Refuted"]].
Proof. vm_compute. reflexivity. Qed.

(** ** The sum (Examples/Sum.v) *)

(** The loop modifies [i] and [s]: of the facts [n = len a], [i = 0],
    [s = 0] before it, R keeps the first. *)
Example sum_R : main_Rs (number (sum_prog sum_pre)) = [("loop.0", sum_pre)].
Proof. vm_compute. reflexivity. Qed.

(** The entry I ∧ R, the exit on the copy [cl.0.i], and the body under
    I ∧ R ∧ b: the bound of [a[i]] and the preservation of I. *)
Example sum_obligations :
  vc_obligations (number (sum_prog sum_pre)) =
  [mkOb (LPre "client" "loop.0" "cl.0") sum_pre
     (FAnd (FAnd (FLe (TConst 0) (TConst 0)) (FLe (TConst 0) (TVar "n"))) (FEq (TVar "n") (TLen "a")));
   mkOb (LResult "client")
     [FEq (TVar "n") (TLen "a");
      FAnd (FAnd (FLe (TConst 0) (TVar "cl.0.i")) (FLe (TVar "cl.0.i") (TVar "n")))
           (FNot (FLt (TVar "cl.0.i") (TVar "n")))]
     (FEq (TVar "cl.0.i") (TVar "n"));
   mkOb (LPre "loop.0" "get" "rd.0") [sum_inv; FEq (TVar "n") (TLen "a"); FLt (TVar "i") (TVar "n")]
     (FAnd (FLe (TConst 0) (TVar "i")) (FLt (TVar "i") (TLen "a")));
   mkOb (LResult "loop.0") [sum_inv; FEq (TVar "n") (TLen "a"); FLt (TVar "i") (TVar "n")]
     (FAnd (FLe (TConst 0) (TAdd (TVar "i") (TConst 1))) (FLe (TAdd (TVar "i") (TConst 1)) (TVar "n")))].
Proof. vm_compute. reflexivity. Qed.

(** Accepted by [check_triple] under [n = len a]; without it R is empty,
    and the entry ([0 ≤ n]) and the bound are refuted: at [i = 0],
    [n = 1], [len a = 0] the invariant and [i < n] hold and the read is
    stuck.  Since stage 6 [check_program] gives the same verdicts. *)
Example sum_verdicts :
  (map (fun p => kinds [fst p]) (check_triple prove (sum_prog sum_pre)),
   map (fun p => kinds [fst p]) (check_triple prove (sum_prog [])),
   verdicts (check_program prove (sum_prog sum_pre)),
   verdicts (check_program prove (sum_prog [])))
  = ([["Proved"]; ["Proved"]; ["Proved"]; ["Proved"]],
     [["Refuted"]; ["Proved"]; ["Refuted"]; ["Proved"]],
     Ok ["Proved"; "Proved"; "Proved"; "Proved"],
     Ok ["Refuted"; "Proved"; "Refuted"; "Proved"]).
Proof. vm_compute. reflexivity. Qed.

(** Without R in the goal on entry, the premise of the lemma of Known:
    the entry is I alone; the body keeps I ∧ R ∧ b. *)
Example sum_without_R :
  map ob_goal (vc_obligations_with false (number (sum_prog sum_pre))) =
  [FAnd (FLe (TConst 0) (TConst 0)) (FLe (TConst 0) (TVar "n"));
   FEq (TVar "cl.0.i") (TVar "n");
   FAnd (FLe (TConst 0) (TVar "i")) (FLt (TVar "i") (TLen "a"));
   FAnd (FLe (TConst 0) (TAdd (TVar "i") (TConst 1))) (FLe (TAdd (TVar "i") (TConst 1)) (TVar "n"))].
Proof. vm_compute. reflexivity. Qed.

(** ** A loop in a procedure *)

(** [drain] of Examples/ProcLoop.v empties [a] by a loop whose invariant
    bounds [len a] by its value on entry, [old.a], a free name of the
    triple of the procedure.  R keeps [x = old.x]: the loop does not
    change [x]. *)
Definition drain_prog : wprog := procloop_prog [] (FEq (TLen "a") (TConst 0)).

Example drain_R :
  proc_Rs (number drain_prog) (hd drain_proc (w_procs (number drain_prog)))
  = [("loop.0", [FEq (TVar "x") (TVar (old_name "x"))])].
Proof. vm_compute. reflexivity. Qed.

(** The body of [drain]: the entry, the result on the copy [cl.0.a];
    the body of the loop: [pop] and the preservation; then the main
    triple. *)
Example drain_verdicts :
  (map (fun ob => (ob_label ob, kinds [ob])) (vc_obligations (number drain_prog)))
  = [(LPre "drain" "loop.0" "cl.0", ["Proved"]); (LResult "drain", ["Proved"]);
     (LPre "loop.0" "pop" "a", ["Proved"]); (LResult "loop.0", ["Proved"]);
     (LResult "client", ["Proved"])].
Proof. vm_compute. reflexivity. Qed.

(** ** Known *)

(** After [while i < i inv false do skip] the pass records [false]: the
    loop ends at once, its entry goal [false] is refuted, and only under
    the loop obligations are the known facts true. *)
Example known_false :
  known [] [("i", TyInt)] [] (CWhile "cl.0" "loop.0" (WLt (WVar "i") (WVar "i")) ffalse CSkip)
  = ([ffalse; FNot (FLt (TVar "i") (TVar "i"))], [("loop.0", [])]).
Proof. vm_compute. reflexivity. Qed.

(** Nested loops: the inner R keeps the outer invariant, which does not
    mention [j]; it loses [j = 0]. *)
Definition nested_cmd : cmd :=
  CWhile "" "" (WLt (WVar "i") (WVar "n")) (FLe (TConst 0) (TVar "i"))
    (CSeq (CAssign "j" (WNum 0))
      (CSeq (CWhile "" "" (WLt (WVar "j") (WVar "i")) (FLe (TConst 0) (TVar "j")) (CAssign "j" (WAdd (WVar "j") (WNum 1))))
            (CAssign "i" (WAdd (WVar "i") (WNum 1))))).

Example nested_R :
  main_Rs (number (mkWProg [("n", TyInt); ("i", TyInt); ("j", TyInt)] [] [FLe (TConst 0) (TVar "n")] nested_cmd ftrue))
  = [("loop.0", [FLe (TConst 0) (TVar "n")]);
     ("loop.1", [FLe (TConst 0) (TVar "n"); FLe (TConst 0) (TVar "i"); FLt (TVar "i") (TVar "n")])].
Proof. vm_compute. reflexivity. Qed.

(** ** Rejections *)

Example read_in_condition :
  verdicts (check_program prove
    (mkWProg dAI [] [] (CIf (WLt (WGet "" "a" (WNum 0)) (WNum 1)) CSkip CSkip) ftrue))
  = Err "a read in a condition".
Proof. vm_compute. reflexivity. Qed.

(** Why the purity of conditions belongs to the admissibility of a
    source program: [wp] reads a condition as a formula, which has no
    reads.  The translation of {true} if a[0] = 0 then skip else skip
    {true} is typed and [modifies] holds; algorithm 1 has no obligation,
    algorithm 2 refutes the bounds of [a[0]], and the run on an empty
    array is stuck.  [source_ok] rejects the program. *)
Definition read_guard : wprog :=
  mkWProg [("a", TyArr)] [] [] (CIf (WEq (WGet "" "a" (WNum 0)) (WNum 0)) CSkip CSkip) ftrue.

Example read_guard_checks :
  let W := number read_guard in
  (translation_ok W, vc_mods_ok W, vc_obligations W, source_ok W, program_ok W)
  = (Ok tt, true, [], Err "a read in a condition", Err "a read in a condition").
Proof. vm_compute. reflexivity. Qed.

Example read_guard_alg2 :
  kinds (trans_obligations (number read_guard)) = ["Refuted"].
Proof. vm_compute. reflexivity. Qed.

Example read_guard_run :
  let '(Sp, P, cl) := translate (number read_guard) in
  evalFuel 10 P [("a", VArr [])] [] (cl_body cl) = Stuck (SBounds [] 0 0).
Proof. vm_compute. reflexivity. Qed.

(** A call of a procedure of the translation.  The table is empty;
    [call loop.0] after a loop has, in the translation, the procedure of
    the loop to call — the checker of the translation, in translation
    mode, knows [loop.j] — while [wp] knows only the table and gives the
    call the goal [false].  The targets of [call] and the names of the
    table are checked on the source table, before the translation adds
    the procedures of the loops. *)
Definition loop_call : wprog :=
  mkWProg [] [] [] (CSeq (CWhile "" "" (WLt (WNum 0) (WNum 0)) ftrue CSkip) (CCall "" "loop.0")) ftrue.

Example loop_call_checks :
  let W := number loop_call in
  (translation_ok W, kinds (vc_obligations W), kinds (trans_obligations W), source_ok W)
  = (Ok tt, ["Refuted"], ["Proved"; "Proved"], Err "unknown function loop.0").
Proof. vm_compute. reflexivity. Qed.

(** A procedure of the table named [loop.5], with no loop: the
    translation checks, the source table does not. *)
Example loop_name_in_table :
  let W := number (mkWProg [] [mkProc "loop.5" [] ftrue [] CSkip] [] CSkip ftrue) in
  (translation_ok W, source_ok W) = (Ok tt, Err "function names").
Proof. vm_compute. reflexivity. Qed.

(** * Stage 6 *)

(** ** Exercise 1 side by side (Examples/Trace.v) *)

(** [wp] substitutes [x + 1] for [x]; the index of the translation
    names it [tmp.1], and every read of [x] after the write gives a name
    equal to it.  One obligation per branch on each side. *)
Example ex1_trace :
  let t := trace_of (ex1_prog [ex1_pre]) in
  (trace_wp t, trace_index t, trace_obs t) =
  (WAnd (WImp (FLt (TConst 0) (TAdd (TVar "x") (TConst 1)))
           (WGoal (LResult "client") (FLe (TConst 1) (TAdd (TVar "x") (TConst 1)))))
        (WImp (FNot (FLt (TConst 0) (TAdd (TVar "x") (TConst 1))))
           (WGoal (LResult "client") (FLe (TConst 1) (TConst 0)))),
   WAll "tmp.0" (WImp (FEq (TVar "tmp.0") (TVar "x"))
    (WAnd (WGoal (LPre "client" "+" "tmp.1") ftrue)
     (WAll "tmp.1" (WImp (FEq (TVar "tmp.1") (TAdd (TVar "tmp.0") (TConst 1)))
      (WAll "tmp.2" (WImp (FEq (TVar "tmp.2") (TVar "tmp.1"))
       (WAnd (WImp (FLt (TConst 0) (TVar "tmp.2"))
               (WAll "tmp.3" (WImp (FEq (TVar "tmp.3") (TVar "tmp.1"))
                 (WGoal (LResult "client") (FLe (TConst 1) (TVar "tmp.3"))))))
             (WImp (FNot (FLt (TConst 0) (TVar "tmp.2")))
               (WGoal (LResult "client") (FLe (TConst 1) (TConst 0))))))))))),
   [mkOb (LResult "client")
      [ex1_pre; FEq (TVar "tmp.0") (TVar "x"); FEq (TVar "tmp.1") (TAdd (TVar "tmp.0") (TConst 1));
       FEq (TVar "tmp.2") (TVar "tmp.1"); FLt (TConst 0) (TVar "tmp.2"); FEq (TVar "tmp.3") (TVar "tmp.1")]
      (FLe (TConst 1) (TVar "tmp.3"));
    mkOb (LResult "client")
      [ex1_pre; FEq (TVar "tmp.0") (TVar "x"); FEq (TVar "tmp.1") (TAdd (TVar "tmp.0") (TConst 1));
       FEq (TVar "tmp.2") (TVar "tmp.1"); FNot (FLt (TConst 0) (TVar "tmp.2"))]
      (FLe (TConst 1) (TConst 0))]).
Proof. vm_compute. reflexivity. Qed.

(** ** The procedure of a loop: the sum (Examples/Sum.v) *)

(** [loop.0] without ghost parameters, with the contract
    ({I ∧ R}, {I ∧ ¬b}, {s, i}); the recursive call takes the name [cl.0]
    of the loop; the client calls it after [i := 0; s := 0]. *)
Example sum_translation :
  (let '(Sp, P, cl) := translate (number (sum_prog sum_pre)) in (Sp, P, cl_body cl)) =
  ([("loop.0", mkHC [] [sum_inv; FEq (TVar "n") (TLen "a")]
                 (FAnd sum_inv (FNot (FLt (TVar "i") (TVar "n")))) ["s"; "i"])],
   [mkFun "loop.0" [] TyUnit
      (ERead "tmp.0" "i" (ERead "tmp.1" "n"
        (EIf (CCmp CLt "tmp.0" "tmp.1")
          (ERead "tmp.2" "s" (ERead "tmp.3" "i" (ERead "tmp.4" "a"
            (EPrim "rd.0" PGet [AVar "tmp.4"; AVar "tmp.3"] (EPrim "tmp.5" PAdd [AVar "tmp.2"; AVar "rd.0"] (EWrite "s" "tmp.5"
            (ERead "tmp.6" "i" (EPrim "tmp.7" PAdd [AVar "tmp.6"; ANum 1] (EWrite "i" "tmp.7"
            (ECall "cl.0" "loop.0" [] [] (ERet AUnit)))))))))))
          (ERet AUnit))))],
   EWrite "i" (ANum 0) (EWrite "s" (ANum 0) (ECall "cl.0" "loop.0" [] [] (ERet AUnit)))).
Proof. vm_compute. reflexivity. Qed.

(** Algorithm 2 on the translation: in [loop.0] the bound of [get], the
    recursive call (the preservation, with R), the result after it and
    that of the branch [else]; in the client the entry and the exit.
    Without [n = len a] the bound and the entry are refuted, as by
    algorithm 1. *)
Example sum_alg2 :
  (map (fun ob => (ob_label ob, kinds [ob])) (trans_obligations (number (sum_prog sum_pre))),
   kinds (trans_obligations (number (sum_prog []))))
  = ([(LPre "loop.0" "get" "rd.0", ["Proved"]); (LPre "loop.0" "loop.0" "cl.0", ["Proved"]);
      (LResult "loop.0", ["Proved"]); (LResult "loop.0", ["Proved"]);
      (LPre "client" "loop.0" "cl.0", ["Proved"]); (LResult "client", ["Proved"])],
     ["Refuted"; "Proved"; "Proved"; "Proved"; "Refuted"; "Proved"]).
Proof. vm_compute. reflexivity. Qed.

(** ** Ghost parameters (Examples/ProcLoop.v) *)

(** [drain]: I mentions [old.a] and R [old.x], so [loop.0] has the ghost
    parameters [gh.a], [gh.x], with [old.y] written [gh.y] in its
    contract.  The body of [drain] passes [old.a], [old.x]; the
    recursive call passes its own [gh.a], [gh.x]. *)
Example drain_translation :
  (let '(Sp, P, _) := translate (number drain_prog) in (skipn 1 Sp, map fd_body P)) =
  ([("loop.0", mkHC [("gh.a", TyArr); ("gh.x", TyInt)]
                 [FLe (TLen "a") (TLen "gh.a"); FEq (TVar "x") (TVar "gh.x")]
                 (FAnd (FLe (TLen "a") (TLen "gh.a")) (FNot (FLt (TConst 0) (TLen "a")))) ["a"])],
   [ECall "cl.0" "loop.0" [] [GOld "a"; GOld "x"] (ERet AUnit);
    ERead "tmp.0" "a" (EPrim "tmp.1" PLength [AVar "tmp.0"]
      (EIf (CCmp CLt (ANum 0) "tmp.1")
        (ERead "tmp.2" "a" (EPrim "tmp.3" PPop [AVar "tmp.2"] (EWrite "a" "tmp.3"
          (ECall "cl.0" "loop.0" [] [GGh "a"; GGh "x"] (ERet AUnit)))))
        (ERet AUnit)))]).
Proof. vm_compute. reflexivity. Qed.

(** Accepted; algorithm 2 has two more obligations than algorithm 1, the
    results of [loop.0], which hold by construction. *)
Example drain_accepted :
  (verdicts (check_program prove drain_prog), kinds (trans_obligations (number drain_prog)))
  = (Ok ["Proved"; "Proved"; "Proved"; "Proved"; "Proved"],
     ["Proved"; "Proved"; "Proved"; "Proved"; "Proved"; "Proved"; "Proved"]).
Proof. vm_compute. reflexivity. Qed.

(** Nested loops in a procedure, Δ = [a : array, i : int]: the outer
    invariant mentions [old.a]; the inner one does not, but its R keeps
    [len a ≤ len old.a], so both procedures get [gh.a].  The body of [f]
    passes [old.a] to [loop.0], the body of [loop.0] its [gh.a] to
    [loop.1]. *)
Definition nested_body : cmd :=
  CWhile "" "" (WLt (WNum 0) (WLen "a")) (FLe (TLen "a") (TLen (old_name "a")))
    (CSeq (CAssign "i" (WNum 0))
      (CSeq (CWhile "" "" (WLt (WVar "i") (WNum 2)) (FLe (TConst 0) (TVar "i"))
               (CAssign "i" (WAdd (WVar "i") (WNum 1))))
            (CPop "a"))).

Definition nested_proc : wproc := mkProc "f" [] (FLe (TLen "a") (TLen (old_name "a"))) ["a"; "i"] nested_body.

Definition nested_prog : wprog := mkWProg dAI [nested_proc] [] (CCall "" "f") ftrue.

Example nested_ghosts :
  (let '(Sp, P, _) := translate (number nested_prog) in
   (map (fun p => (fst p, hc_ghost (snd p), hc_pre (snd p))) Sp, map fd_body P)) =
  ([("f", [], []);
    ("loop.0", [("gh.a", TyArr)], [FLe (TLen "a") (TLen "gh.a")]);
    ("loop.1", [("gh.a", TyArr)], [FLe (TConst 0) (TVar "i"); FLe (TLen "a") (TLen "gh.a"); FLt (TConst 0) (TLen "a")])],
   [ECall "cl.0" "loop.0" [] [GOld "a"] (ERet AUnit);
    ERead "tmp.0" "a" (EPrim "tmp.1" PLength [AVar "tmp.0"]
      (EIf (CCmp CLt (ANum 0) "tmp.1")
        (EWrite "i" (ANum 0) (ECall "cl.1" "loop.1" [] [GGh "a"]
          (ERead "tmp.2" "a" (EPrim "tmp.3" PPop [AVar "tmp.2"] (EWrite "a" "tmp.3"
            (ECall "cl.0" "loop.0" [] [GGh "a"] (ERet AUnit)))))))
        (ERet AUnit)));
    ERead "tmp.0" "i"
      (EIf (CCmp CLt "tmp.0" (ANum 2))
        (ERead "tmp.1" "i" (EPrim "tmp.2" PAdd [AVar "tmp.1"; ANum 1] (EWrite "i" "tmp.2"
          (ECall "cl.1" "loop.1" [] [GGh "a"] (ERet AUnit)))))
        (ERet AUnit))]).
Proof. vm_compute. reflexivity. Qed.

Example nested_accepted :
  verdicts (check_program prove nested_prog) = Ok ["Proved"; "Proved"; "Proved"; "Proved"; "Proved"; "Proved"].
Proof. vm_compute. reflexivity. Qed.

(** The main command has no [old]: an invariant there is over Δ.  The
    loop would pass the ghost argument [old.a], which the checker of the
    translation allows only inside a procedure; [source_ok] rejects the
    invariant first. *)
Example main_old_rejected :
  verdicts (check_program prove
    (mkWProg dAI [] [] (CWhile "" "" (WLt (WNum 0) (WLen "a")) (FLe (TLen "a") (TLen (old_name "a"))) (CPop "a")) ftrue))
  = Err "an invariant: scope or sorts".
Proof. vm_compute. reflexivity. Qed.

(** An invariant of a procedure is over Δ and [old.x].  [gh.x] is a name
    of the translation: Known keeps [x = old.x] in R, so the procedure of
    the loop gets the ghost parameter [gh.x], which would bind the name
    written in the source.  Algorithm 2 then proves all four obligations
    of the translation, while algorithm 1 refutes [x = gh.x] on entry.
    [source_ok] rejects both invariants with [gh.x]; [x = old.x] is
    accepted. *)
Definition ghost_inv_prog (inv : formula) : wprog :=
  mkWProg [("x", TyInt)] [mkProc "p" [] ftrue [] (CWhile "" "" (WLt (WNum 0) (WNum 0)) inv CSkip)]
    [] (CCall "" "p") ftrue.

Example ghost_inv_rejected :
  map (fun inv => (verdicts (check_program prove (ghost_inv_prog inv)),
                   kinds (trans_obligations (number (ghost_inv_prog inv)))))
    [FEq (TVar "x") (TVar (gh_name "x")); FEq (TVar (gh_name "x")) (TVar (gh_name "x"));
     FEq (TVar "x") (TVar (old_name "x"))]
  = [(Err "an invariant: scope or sorts", ["Proved"; "Proved"; "Proved"; "Proved"]);
     (Err "an invariant: scope or sorts", ["Proved"; "Proved"; "Proved"; "Proved"]);
     (Ok ["Proved"; "Proved"], ["Proved"; "Proved"; "Proved"; "Proved"])].
Proof. vm_compute. reflexivity. Qed.

(** * Stage 7 *)

(** The qualifiers removed at every constraint with an unknown goal and
    those kept, in order; the rounds. *)
Definition wsteps (log : list wevent) : list (label * list formula * list formula) :=
  flat_map (fun e => match e with
                     | WStep l _ rem kept => [(l, map (fun r => fst (fst r)) rem, kept)]
                     | WRound _ => []
                     end) log.

Definition wrounds (log : list wevent) : list nat :=
  flat_map (fun e => match e with WRound n => [n] | WStep _ _ _ _ => [] end) log.

Definition q_lo : formula := FLe (TConst 0) (TVar "i").
Definition q_hi : formula := FLe (TVar "i") (TVar "n").
Definition q_lt : formula := FLt (TVar "i") (TVar "n").
Definition q_zero : formula := FEq (TVar "i") (TConst 0).

Definition kappa (us : list term) : formula := FKappa "κ" (map UInt us).

(** ** The unknown at the head of the loop *)

(** [κ(n, i, s)] over the integer state variables; the entry
    [κ(n, 0, 0) ∧ R], the exit on the copies, the bound under [κ] and
    the preservation [κ(n, i + 1, s + rd.0)]: the obligations of
    algorithm 1, with the arguments substituted by [wp]. *)
Example sum_kappa_obligations :
  match instantiate (number (sum_open ftrue)) (sum_template sum_quals) with
  | Ok (Wk, D) => Some (map kd_formals D, map (fun ob => (ob_hyps ob, ob_goal ob)) (vc_obligations Wk))
  | Err _ => None
  end =
  Some ([[("n", SInt); ("i", SInt); ("s", SInt)]],
        [([FEq (TVar "n") (TLen "a")],
          FAnd (kappa [TVar "n"; TConst 0; TConst 0]) (FEq (TVar "n") (TLen "a")));
         ([FEq (TVar "n") (TLen "a");
           FAnd (kappa [TVar "n"; TVar "cl.0.i"; TVar "cl.0.s"]) (FNot (FLt (TVar "cl.0.i") (TVar "n")))],
          FEq (TVar "cl.0.i") (TVar "n"));
         ([kappa [TVar "n"; TVar "i"; TVar "s"]; FEq (TVar "n") (TLen "a"); q_lt],
          FAnd q_lo (FLt (TVar "i") (TLen "a")));
         ([kappa [TVar "n"; TVar "i"; TVar "s"]; FEq (TVar "n") (TLen "a"); q_lt],
          kappa [TVar "n"; TAdd (TVar "i") (TConst 1); TAdd (TVar "s") (TVar "rd.0")])]).
Proof. vm_compute. reflexivity. Qed.

(** ** The sum (Examples/Sum.v) *)

(** The second half of demonstration 1: from [true] and the four
    qualifiers, round 1 removes [i < n] at the entry and [i = 0] at the
    preservation, round 2 removes nothing.  The program inferred is the
    numbered sum of the first half, with [0 ≤ i ∧ i ≤ n], and the
    recheck proves its four obligations. *)
Example infer_sum :
  (let '(log, r) := infer prove (sum_open ftrue) (sum_template sum_quals) in
   (wsteps log, wrounds log,
    match r with Inferred W sol rep => Some (sol, W, kinds (map fst rep)) | _ => None end)) =
  ([(LPre "client" "loop.0" "cl.0", [q_lt], [q_lo; q_hi; q_zero]);
    (LResult "loop.0", [q_zero], [q_lo; q_hi]);
    (LPre "client" "loop.0" "cl.0", [], [q_lo; q_hi]);
    (LResult "loop.0", [], [q_lo; q_hi])],
   [1%nat; 2%nat],
   Some ([("κ", [q_lo; q_hi])], number (sum_prog sum_pre), ["Proved"; "Proved"; "Proved"; "Proved"])).
Proof. vm_compute. reflexivity. Qed.

(** The removals with their obligations and counter-models: [0 < n] at
    [n = 0], [i + 1 = 0] at [i = 0], [n = 1]. *)
Example infer_sum_removals :
  flat_map (fun e => match e with
                     | WStep _ _ rem _ => map (fun r => (fst (fst r), ob_goal (snd (fst r)), cm_int (snd r))) rem
                     | WRound _ => []
                     end) (fst (infer prove (sum_open ftrue) (sum_template sum_quals))) =
  [(q_lt, FLt (TConst 0) (TVar "n"), [("n", 0)]);
   (q_zero, FEq (TAdd (TVar "i") (TConst 1)) (TConst 0), [("i", 0); ("n", 1)])].
Proof. vm_compute. reflexivity. Qed.

(** Without [0 ≤ i] among the qualifiers the abstraction is too coarse:
    [i ≤ n] alone is kept, and the bound [0 ≤ i] of the read is refuted
    at [i = −1].  With the fixed part [0 ≤ i] the same qualifiers give
    the invariant of the first half. *)
Example infer_no_lower :
  (match snd (infer prove (sum_open ftrue) (sum_template quals_no_lower)) with
   | IRefuted ob m => Some (ob_label ob, ob_goal ob, cm_int m, cm_len m)
   | _ => None
   end,
   match snd (infer prove (sum_open q_lo) (sum_template quals_no_lower)) with
   | Inferred W sol _ => Some (sol, W)
   | _ => None
   end) =
  (Some (LPre "loop.0" "get" "rd.0", q_lo, [("i", -1); ("n", 0)], [("a", 0)]),
   Some ([("κ", [q_hi])], number (sum_prog sum_pre))).
Proof. vm_compute. reflexivity. Qed.

(** Without [n = len a] the entry removes [i ≤ n] and [i < n]; with
    [0 ≤ i] left the exit [i = n] is refuted.  Without a template the
    invariant [true] is refuted at the same exit. *)
Example infer_refuted_exit :
  map (fun r => match snd r with IRefuted ob _ => Some (ob_label ob, ob_hyps ob, ob_goal ob) | _ => None end)
    [infer prove (mkWProg dS [] [] (sum_cmd_with ftrue) sum_post) (sum_template sum_quals);
     infer prove (sum_open ftrue) []] =
  [Some (LResult "client", [FLe (TConst 0) (TVar "cl.0.i"); FNot (FLt (TVar "cl.0.i") (TVar "n"))],
         FEq (TVar "cl.0.i") (TVar "n"));
   Some (LResult "client", [FEq (TVar "n") (TLen "a"); FNot (FLt (TVar "cl.0.i") (TVar "n"))],
         FEq (TVar "cl.0.i") (TVar "n"))].
Proof. vm_compute. reflexivity. Qed.

(** [Unknown] while weakening is [Undecided], as in lecture 9: an oracle
    that never answers stops at the first query, the qualifier [0 ≤ i]
    at the entry. *)
Definition no_answer (ob : obligation) : verdict unit := Unknown "no answer".

Example infer_undecided :
  match snd (infer no_answer (sum_open ftrue) (sum_template sum_quals)) with
  | IUndecided ob why => Some (ob_label ob, ob_goal ob, why)
  | _ => None
  end = Some (LPre "client" "loop.0" "cl.0", FLe (TConst 0) (TConst 0), "no answer").
Proof. vm_compute. reflexivity. Qed.

(** Failures of the input, before weakening and with an empty trace: a
    template for a loop the program does not have, two templates for
    one loop, a qualifier over a length or over a name outside the
    integer state variables, an undeclared variable in the program. *)
Example infer_failures :
  map (fun r => match r with (log, IFailed why) => Some (length log, why) | _ => None end)
    [infer prove (sum_open ftrue) (app (sum_template sum_quals) [("loop.3", mkHole "κ'" [])]);
     infer prove (sum_open ftrue) (app (sum_template sum_quals) (sum_template []));
     infer prove (sum_open ftrue) (sum_template [FLt (TVar "i") (TLen "a")]);
     infer prove (sum_open ftrue) (sum_template [FLt (TVar "i") (TVar "m")]);
     infer prove (mkWProg dS [] sum_pre (CSeq (CAssign "i" (WVar "z")) (sum_cmd_with ftrue)) sum_post)
       (sum_template sum_quals)] =
  [Some (0%nat, "a template for an unknown loop: loop.3"); Some (0%nat, "two templates for one loop");
   Some (0%nat, "the qualifiers: scope or sorts"); Some (0%nat, "the qualifiers: scope or sorts");
   Some (0%nat, "not a state variable: z")].
Proof. vm_compute. reflexivity. Qed.

(** An unknown written in the program is no fixed part.  With Δ = {x},
    the invariant [K()] and a template for [K] — one formal parameter
    [x], no qualifiers — [apply_prog] would substitute the solution into
    the written [K()] as well and leave the invariant [true], which the
    recheck accepts.  The checker of the program rejects [K()] as an
    invariant out of its scope; [instantiate] refuses it before anything
    else. *)
Definition kappa_written : wprog :=
  mkWProg [("x", TyInt)] [] [] (CWhile "" "" (WLt (WNum 0) (WNum 0)) (FKappa "K" []) CSkip) ftrue.

Example infer_kappa_written :
  (program_ok (number kappa_written),
   match infer prove kappa_written [("loop.0", mkHole "K" [])] with
   | (log, IFailed why) => Some (length log, why)
   | _ => None
   end)
  = (Err "an invariant: scope or sorts", Some (0%nat, "an unknown in a written invariant")).
Proof. vm_compute. reflexivity. Qed.

(** * Stage 8 *)

(** A verdict by its kind, with the reason of [Unknown]; for the oracle
    with a table, the name of the lemma. *)
Definition vkind {C} (v : verdict C) : string :=
  match v with Proved _ => "Proved" | Refuted _ => "Refuted" | Unknown why => why end.

Definition lkind {C} (v : verdict (C + string)) : string :=
  match v with
  | Proved (inl _) => "Proved"
  | Proved (inr name) => "lemma " ++ name
  | Refuted _ => "Refuted"
  | Unknown why => why
  end.

Definition vkinds {C} (k : verdict C -> string) (r : result string (list (obligation * verdict C)))
  : result string (list string) :=
  match r with Ok l => Ok (map (fun p => k (snd p)) l) | Err e => Err e end.

(** ** The split of disequalities *)

Definition dropped : string :=
  "after the elimination of equalities: the model of the fragment does not falsify the obligation (a dropped hypothesis)".

(** [a ≠ b, a = b ⊢ false]: the solver drops [a ≠ b] and its model
    [a = b] is no counter-model; split, both cases are cycles. *)
Definition neq_ab : obligation :=
  mkOb (LResult "t") [FNot (FEq (TVar "a") (TVar "b")); FEq (TVar "a") (TVar "b")] (FAtom (BConst false)).

Example neq_contradiction :
  (vkind (prove neq_ab), vkind (neq_oracle prove neq_ab),
   match neq_oracle prove neq_ab with Proved cs => length cs | _ => 0%nat end) =
  (dropped, "Proved", 2%nat).
Proof. vm_compute. reflexivity. Qed.

(** Two disequalities in one conjunction give four parts, the cases of
    the first varying slowest; the hypotheses are split into conjuncts. *)
Definition neq_two : obligation :=
  mkOb (LResult "t") [FAnd (FNot (FEq (TVar "a") (TVar "b"))) (FNot (FEq (TVar "c") (TConst 0)))]
    (FLe (TVar "a") (TVar "a")).

Example neq_four_parts :
  map ob_hyps (neq_parts neq_two) =
  [[FLt (TVar "a") (TVar "b"); FLt (TVar "c") (TConst 0)];
   [FLt (TVar "a") (TVar "b"); FLt (TConst 0) (TVar "c")];
   [FLt (TVar "b") (TVar "a"); FLt (TVar "c") (TConst 0)];
   [FLt (TVar "b") (TVar "a"); FLt (TConst 0) (TVar "c")]].
Proof. vm_compute. reflexivity. Qed.

(** An obligation without disequalities goes to the inner oracle as it
    is, its conjunctions unsplit: those of demonstration 3. *)
Example neq_none : map neq_parts mult_obligations = map (fun ob => [ob]) mult_obligations.
Proof. vm_compute. reflexivity. Qed.

(** [if i = n then skip else x := a[i]]: the read of the [else] branch
    is in bounds by [i ≠ n] and [i ≤ n], which the solver cannot use. *)
Definition dANI : senv := [("a", TyArr); ("n", TyInt); ("i", TyInt); ("x", TyInt)].

Definition neq_prog (φ : list formula) : wprog :=
  mkWProg dANI [] φ (CIf (WEq (WVar "i") (WVar "n")) CSkip (CAssign "x" (WGet "" "a" (WVar "i")))) ftrue.

Definition neq_pre : list formula :=
  [FEq (TVar "n") (TLen "a"); FLe (TConst 0) (TVar "i"); FLe (TVar "i") (TVar "n")].

Example neq_bound_obligation :
  map (fun ob => (ob_label ob, ob_hyps ob, ob_goal ob)) (vc_obligations (number (neq_prog neq_pre))) =
  [(LPre "client" "get" "rd.0",
    app neq_pre [FNot (FEq (TVar "i") (TVar "n"))],
    FAnd (FLe (TConst 0) (TVar "i")) (FLt (TVar "i") (TLen "a")))].
Proof. vm_compute. reflexivity. Qed.

(** The solver alone: [Unknown]; split: proved, by [i < n] in one case
    and a contradiction with [i ≤ n] in the other.  Without [i ≤ n] the
    case [n < i] is refuted, and the counter-model [n = 0], [i = 1],
    [len a = 0] falsifies the original obligation. *)
Example neq_bound :
  (vkinds vkind (check_program prove (neq_prog neq_pre)),
   vkinds vkind (check_program (neq_oracle prove) (neq_prog neq_pre))) =
  (Ok [dropped], Ok ["Proved"]).
Proof. vm_compute. reflexivity. Qed.

Example neq_bound_refuted :
  match check_program (neq_oracle prove) (neq_prog (firstn 2 neq_pre)) with
  | Ok [(_, Refuted m)] => Some m
  | _ => None
  end = Some (mkCModel [("n", 0); ("i", 1)] [] [("a", 0)]).
Proof. vm_compute. reflexivity. Qed.

(** ** Demonstration 3 (Examples/Mult.v) *)

(** The three obligations of algorithm 1: the entry, the exit on the
    copies, the preservation [0 ≤ x + m] with [i < n] and R = [0 ≤ m]
    among the hypotheses. *)
Example mult_obligations_shape :
  map (fun ob => (ob_label ob, ob_hyps ob, ob_goal ob)) mult_obligations =
  [(LPre "client" "loop.0" "cl.0", mult_pre, FAnd mult_inv (FLe (TConst 0) (TVar "m")));
   (LResult "client",
    app mult_pre [FAnd (FAnd (FLe (TConst 0) (TVar "m")) (FLe (TConst 0) (TVar "cl.0.x")))
                       (FNot (FLt (TVar "cl.0.i") (TVar "n")))],
    FLe (TConst 0) (TVar "cl.0.x"));
   (LResult "loop.0", [mult_inv; FLe (TConst 0) (TVar "m"); FLt (TVar "i") (TVar "n")],
    FAnd (FLe (TConst 0) (TVar "m")) (FLe (TConst 0) (TAdd (TVar "x") (TVar "m"))))].
Proof. vm_compute. reflexivity. Qed.

(** The solver proves the entry and the exit and does not decide the
    preservation; with the table the program is accepted, the mark of
    the lemma on exactly one obligation, the one the solver did not
    decide.  Over the split of disequalities, the same. *)
Example mult_verdicts :
  (vkinds vkind (check_program prove mult_prog),
   vkinds lkind (check_program (lemma_oracle mult_table prove) mult_prog),
   vkinds lkind (check_program (lemma_oracle mult_table (neq_oracle prove)) mult_prog)) =
  (Ok ["Proved"; "Proved"; "the goal is outside the difference fragment"],
   Ok ["Proved"; "Proved"; "lemma mult_valid"],
   Ok ["Proved"; "Proved"; "lemma mult_valid"]).
Proof. vm_compute. reflexivity. Qed.

Example mult_one_lemma :
  match vkinds lkind (check_program (lemma_oracle mult_table prove) mult_prog) with
  | Ok l => length (filter (fun s => prefix "lemma " s) l)
  | Err _ => 0%nat
  end = 1%nat.
Proof. vm_compute. reflexivity. Qed.

(** One entry per obligation, under the one name of the theorem. *)
Example mult_table_names : map lm_name mult_table = ["mult_valid"; "mult_valid"; "mult_valid"].
Proof. vm_compute. reflexivity. Qed.

(** The match is exact: the short form [0 ≤ m, 0 ≤ x ⊢ 0 ≤ x + m] of the
    plan of the lecture is in no entry, and stays [Unknown]. *)
Definition mult_short : obligation :=
  mkOb (LResult "loop.0") [FLe (TConst 0) (TVar "m"); FLe (TConst 0) (TVar "x")]
    (FLe (TConst 0) (TAdd (TVar "x") (TVar "m"))).

Example mult_short_unknown :
  (match lookup mult_table mult_short with Some _ => true | None => false end,
   lkind (lemma_oracle mult_table prove mult_short)) =
  (false, "the goal is outside the difference fragment").
Proof. vm_compute. reflexivity. Qed.

(** * Stage 9 *)

(** ** The checker of the heap variant *)

Definition htriple_of (c : cmd) : htriple := mkHTriple ["n"; "x"] ["a"; "b"] [] c ftrue.

(** Rejected: a loop, a call, an assignment to an address name, an
    undeclared variable, [len] and [pop] of an integer, a read in a
    condition; a name declared twice or reserved; a precondition with
    [len] of an integer, a postcondition with an undeclared name. *)
Example heap_rejections :
  map (fun H => ty_heap (hnumber H))
    [htriple_of (CWhile "" "" (WLt (WVar "n") (WNum 0)) ftrue CSkip);
     htriple_of (CCall "" "p");
     htriple_of (CAssign "a" (WNum 0));
     htriple_of (CAssign "z" (WNum 0));
     htriple_of (CAssign "x" (WLen "n"));
     htriple_of (CPop "n");
     htriple_of (CAssign "x" (WVar "y"));
     htriple_of (CIf (WEq (WGet "" "a" (WNum 0)) (WNum 0)) CSkip CSkip);
     mkHTriple ["a"] ["a"] [] CSkip ftrue;
     mkHTriple ["old"] ["a"] [] CSkip ftrue;
     mkHTriple ["n"] ["a"] [FLt (TConst 0) (TLen "n")] CSkip ftrue;
     mkHTriple ["n"] ["a"] [] CSkip (FEq (TVar "z") (TConst 0))] =
  [Err "a loop in the heap variant"; Err "a call in the heap variant: p";
   Err "an address name is immutable: a"; Err "not a variable: z";
   Err "not an address name: n"; Err "not an address name: n"; Err "not a variable: y";
   Err "a read in a condition"; Err "variables and address names"; Err "variables and address names";
   Err "the pre- and postcondition: scope or sorts"; Err "the pre- and postcondition: scope or sorts"].
Proof. vm_compute. reflexivity. Qed.

(** An address name is an integer too: written into an array, compared
    in a condition.  Demonstration 2 is typed. *)
Example heap_typed :
  (ty_heap (hnumber (htriple_of (CSeq (CSet "a" (WNum 0) (WVar "b")) (CIf (WEq (WVar "a") (WVar "b")) CSkip (CPop "b"))))),
   ty_heap (hnumber pop_safe)) = (Ok tt, Ok tt).
Proof. vm_compute. reflexivity. Qed.

(** ** The evaluator *)

Definition hst (vs : list (string * Z)) (h : heap) : hstate := mkHState vs h.

(** The command of demonstration 2 at two addresses: [x] is the last
    element of [a], [b] is emptied.  At one address: the read is out of
    bounds of the shortened array. *)
Example heap_pop_runs :
  [hrun pop_cmd (hst [("n", 0); ("x", 0); ("a", 1); ("b", 2)] [(1, [5; 6; 7]); (2, [8])]);
   hrun pop_cmd (hst [("n", 0); ("x", 0); ("a", 1); ("b", 1)] [(1, [5; 6; 7])])] =
  [HDone (hst [("n", 3); ("x", 7); ("a", 1); ("b", 2)] [(1, [5; 6; 7]); (2, [])]);
   HStuck (SBounds [5; 6] 2 2)].
Proof. vm_compute. reflexivity. Qed.

(** A write through [a] is seen through [b] at the same address; [pop]
    of an empty array, an absent variable, an address without an array. *)
Example heap_runs :
  [hrun (CSeq (CSet "a" (WNum 0) (WNum 9)) (CAssign "x" (WGet "" "b" (WNum 0))))
     (hst [("x", 0); ("a", 0); ("b", 0)] [(0, [1; 2])]);
   hrun (CPop "a") (hst [("a", 0)] [(0, [])]);
   hrun (CAssign "x" (WVar "y")) (hst [("x", 0)] []);
   hrun (CPop "a") (hst [("a", 3)] [(0, [1])])] =
  [HDone (hst [("x", 9); ("a", 0); ("b", 0)] [(0, [9; 2])]);
   HStuck SEmpty; HStuck (SAbsent "y"); HStuck (SAbsent "a")].
Proof. vm_compute. reflexivity. Qed.

(** ** Demonstration 2 (Examples/Pop.v) *)

(** Exercise 11: the goal of [pop] and the three cases of [a], the
    hypotheses after the precondition. *)
Example exercise11_obligations :
  map (fun ob => (ob_label ob, ob_hyps ob, ob_goal ob)) (heap_obligations (hnumber pop_alias)) =
  [(LPre "client" "pop" "b", nonempty, FLt (TConst 0) (TLen "b"));
   (LPre "client" "get" "rd.0", app nonempty [FLt (TVar "a") (TVar "b")],
    FAnd (FLe (TConst 0) (TSub (TLen "a") (TConst 1))) (FLt (TSub (TLen "a") (TConst 1)) (TLen "a")));
   (LPre "client" "get" "rd.0", app nonempty [FEq (TVar "a") (TVar "b"); FEq (TLen "a") (TLen "b")],
    FAnd (FLe (TConst 0) (TSub (TLen "a") (TConst 1)))
         (FLt (TSub (TLen "a") (TConst 1)) (TSub (TLen "b") (TConst 1))));
   (LPre "client" "get" "rd.0", app nonempty [FLt (TVar "b") (TVar "a")],
    FAnd (FLe (TConst 0) (TSub (TLen "a") (TConst 1))) (FLt (TSub (TLen "a") (TConst 1)) (TLen "a")))].
Proof. vm_compute. reflexivity. Qed.

(** With [a ≠ b]: the solver alone does not close the case [a = b];
    with the split of Oracle/Neq.v it is accepted. *)
Example pop_safe_verdicts :
  (vkinds vkind (check_heap prove pop_safe), vkinds vkind (check_heap (neq_oracle prove) pop_safe)) =
  (Ok ["Proved"; "Proved"; dropped; "Proved"], Ok ["Proved"; "Proved"; "Proved"; "Proved"]).
Proof. vm_compute. reflexivity. Qed.

(** Without it: the case [a = b] is refuted by one address and arrays of
    one element; the state made from the counter-model is admissible,
    satisfies the precondition, and its run is stuck. *)
Definition pop_cm : cmodel := mkCModel [("b", 0); ("a", 0)] [] [("b", 1); ("a", 1)].

Example pop_alias_refuted :
  (vkinds vkind (check_heap (neq_oracle prove) pop_alias),
   match check_heap (neq_oracle prove) pop_alias with
   | Ok l => map (fun p => match snd p with Refuted m => Some m | _ => None end) l
   | Err _ => []
   end) =
  (Ok ["Proved"; "Proved"; "Refuted"; "Proved"], [None; None; Some pop_cm; None]).
Proof. vm_compute. reflexivity. Qed.

Example pop_alias_run :
  let s := state_of_cmodel pop_alias pop_cm in
  (s, hadm pop_alias s, forallb (pevalb no_kappa (hval s)) (h_pre pop_alias), hrun (h_cmd pop_alias) s) =
  (hst [("n", 0); ("x", 0); ("a", 0); ("b", 0)] [(0, [0])], true, true, HStuck (SBounds [] 0 0)).
Proof. vm_compute. reflexivity. Qed.

(** The check may also come from the program: in [if a = b then skip
    else …] the hypothesis [¬(a = b)] is split as the precondition was. *)
Example pop_guarded :
  let H := mkHTriple ["n"; "x"] ["a"; "b"] nonempty (CIf (WEq (WVar "a") (WVar "b")) CSkip pop_cmd) ftrue in
  (vkinds vkind (check_heap prove H), vkinds vkind (check_heap (neq_oracle prove) H)) =
  (Ok ["Proved"; "Proved"; dropped; "Proved"], Ok ["Proved"; "Proved"; "Proved"; "Proved"]).
Proof. vm_compute. reflexivity. Qed.

(** ** The bounds of the rule *)

(** Two names under [len] after [pop c]: 3² branches, two reads in each,
    and the goal of [pop]. *)
Example pop_nine_branches :
  let k := hwp "client" (CSeq (CAssign "x" (WGet "rd.0" "a" (WNum 0))) (CAssign "y" (WGet "rd.1" "b" (WNum 0))))
             (WGoal (LResult "client") ftrue) in
  (aliases "c" k,
   length (heap_obligations (hnumber (mkHTriple ["x"; "y"] ["a"; "b"; "c"] []
     (CSeq (CPop "c") (CSeq (CAssign "x" (WGet "" "a" (WNum 0))) (CAssign "y" (WGet "" "b" (WNum 0))))) ftrue)))) =
  (["a"; "b"], 19%nat).
Proof. vm_compute. reflexivity. Qed.

(** No congruence outside the rule of [pop]: from [a = c] and
    [0 < len a] nothing follows about [len c], and the read of [c[0]] is
    refuted.  The counter-model gives [a] and [c] one address and two
    lengths, so it is no state: the state made from it takes the length
    of [a], and the run ends normally. *)
Example heap_no_congruence :
  let H := mkHTriple ["x"] ["a"; "c"] [FEq (TVar "a") (TVar "c"); FLt (TConst 0) (TLen "a")]
             (CAssign "x" (WGet "" "c" (WNum 0))) ftrue in
  match check_heap (neq_oracle prove) H with
  | Ok [(_, Refuted m)] => Some (cm_len m, hrun (h_cmd H) (state_of_cmodel H m))
  | _ => None
  end = Some ([("c", 0); ("a", 1)], HDone (hst [("x", 0); ("a", 0); ("c", 0)] [(0, [0])])).
Proof. vm_compute. reflexivity. Qed.

(** * Stage 10 *)

(** ** The obligations of lecture 9, embedded

    The test of compatibility of the plan (stage 10): a program of
    lecture 9 without lists, embedded, with its refinement contracts as
    Hoare contracts over the empty state — no ghosts, the same
    preconditions and postcondition, no [modifies] — gets from algorithm
    2 exactly the obligations of [gen] of lecture 9 under its rule of
    calls [RuleName]; so does a client without free variables.  The
    equality is syntactic: labels, hypotheses in order, goals.  A test,
    not a theorem (level 3). *)

Definition embed_spec (S : Liquid.Refine.Spec.spec) : hspec :=
  map (fun p => (fst p, mkHC [] (Liquid.Refine.Spec.c_pre (snd p)) (Liquid.Refine.Spec.c_post (snd p)) [])) S.

Fixpoint obs_eqb (l1 l2 : list obligation) : bool :=
  match l1, l2 with
  | [], [] => true
  | o1 :: l1', o2 :: l2' => ob_eqb o1 o2 && obs_eqb l1' l2'
  | _, _ => false
  end.

Definition same_prog (P : Liquid.Lang.Syntax.prog) (S : Liquid.Refine.Spec.spec) : option bool :=
  match embed_prog P with
  | Some P' =>
      Some (obs_eqb (prog_obligations [] (embed_spec S) P')
                    (Liquid.Refine.Check.prog_obligations Liquid.Refine.Wp.RuleName P S))
  | None => None
  end.

Definition same_client (P : Liquid.Lang.Syntax.prog) (S : Liquid.Refine.Spec.spec)
  (cl : Liquid.Refine.Check.client) : option bool :=
  match embed_prog P, embed_expr (Liquid.Refine.Check.cl_expr cl), Liquid.Refine.Check.cl_env cl with
  | Some P', Some e, [] =>
      Some (obs_eqb (client_obligations [] (embed_spec S) P'
                       (mkClient (Liquid.Refine.Check.cl_pre cl) e (Liquid.Refine.Check.cl_post cl)))
                    (Liquid.Refine.Check.client_obligations Liquid.Refine.Wp.RuleName P S cl))
  | _, _, _ => None
  end.

Example lecture9_programs_same :
  [same_prog Liquid.Examples.Bounded.bounded Liquid.Examples.Bounded.bounded_spec;
   same_prog Liquid.Examples.Bounded.bounded3 Liquid.Examples.Bounded.bounded_spec;
   same_prog Liquid.Examples.Inc.inc_prog Liquid.Examples.Inc.inc_spec;
   same_prog Liquid.Examples.Sum.sum_prog Liquid.Examples.Sum.sum_spec;
   same_prog Liquid.Examples.Sum.sum_prog_le Liquid.Examples.Sum.sum_spec;
   same_prog Liquid.Examples.Loop.loop_prog Liquid.Examples.Loop.loop_spec;
   same_prog Liquid.Examples.Flags.flags_prog Liquid.Examples.Flags.flags_spec] =
  [Some true; Some true; Some true; Some true; Some true; Some true; Some true].
Proof. vm_compute. reflexivity. Qed.

Example lecture9_clients_same :
  app (map (fun c => same_client Liquid.Examples.Bounded.bounded Liquid.Examples.Bounded.bounded_spec c)
         [Liquid.Examples.Bounded.client_f1; Liquid.Examples.Bounded.client_f2;
          Liquid.Examples.Bounded.client_f2_dropped; Liquid.Examples.Calls.client_twice])
   (app (map (fun c => same_client Liquid.Examples.Flags.flags_prog Liquid.Examples.Flags.flags_spec c)
           [Liquid.Examples.Flags.client_yes; Liquid.Examples.Flags.client_yes0;
            Liquid.Examples.Flags.client_choose; Liquid.Examples.Flags.client_choose_false])
        [same_client Liquid.Examples.Inc.inc_prog Liquid.Examples.Inc.inc_spec Liquid.Examples.Inc.client_inc0]) =
  repeat (Some true) 9.
Proof. vm_compute. reflexivity. Qed.

(** The example with lists does not embed. *)
Example lecture9_lists_out : same_prog Liquid.Examples.Append.append_prog Liquid.Examples.Append.append_spec = None.
Proof. vm_compute. reflexivity. Qed.
