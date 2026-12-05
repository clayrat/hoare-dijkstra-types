(* The demonstrations of the lecture, from the extract.  Each prints into a
   buffer; main.ml prints them (make demo), regress.ml compares them with
   lecture10.expected.

   1. The sum of an array: the invariant given, then found by weakening.
   2. Shortening through a second name: accepted with a ≠ b, refuted
      without it, the run of the counter-model stuck.
   3. A loop whose wp is not linear: Unknown from the solver, then the
      answer "lemma".  With exercise 4.
   4. The command of exercise 1: algorithms 1 and 2 side by side. *)
open Hoare
open Pretty

let bprintf = Printf.bprintf
let fuel = zi 1000

let header b title = bprintf b "\n=== %s ===\n" title
let section b s = bprintf b "\n-- %s\n" s

(* The obligations of a check with their verdicts, the certificates
   printed by [v]. *)
let report_with v b r =
  match r with
  | Err e -> bprintf b "  error: %s\n" e
  | Ok l ->
      List.iter
        (fun ((ob : obligation), vd) -> bprintf b "  [%s]\n    %s\n    %s\n" (label ob.ob_label) (obligation ob) (v 6 vd))
        l;
      bprintf b "  => %s\n" (if all_proved l then "accepted" else "rejected")

let report b r = report_with verdict b r

(* One line per obligation: the label and the verdict without its certificate. *)
let report_short b r =
  match r with
  | Err e -> bprintf b "  error: %s\n" e
  | Ok l ->
      List.iter (fun ((ob : obligation), v) -> bprintf b "  [%s] %s\n" (label ob.ob_label) (verdict_short v)) l;
      bprintf b "  => %s\n" (if all_proved l then "accepted" else "rejected")

let obligations b obs =
  List.iter (fun (ob : obligation) -> bprintf b "    [%s] %s\n" (label ob.ob_label) (obligation ob)) obs

let rtable b (rs : rtable) =
  List.iter (fun (lp, fs) -> bprintf b "  R of %s: %s\n" lp (formulas fs)) rs

(* The translation of a numbered program: contracts, procedures, client. *)
let translation b w =
  let (sp, p), cl = translate (number w) in
  (match p with [] -> () | _ -> bprintf b "%s\n" (program sp p));
  bprintf b "%s\n" (client cl)

(* A run of a WHILE program: its translation from the state [s]. *)
let run b name w s =
  let (_, p), cl = translate (number w) in
  bprintf b "  run %s: %s\n" name (answer (evalFuel fuel p s [] cl.cl_body))

let arr l = VArr (List.map zi l)
let int n = VInt (zi n)

(* ---- 1. the sum of an array ---- *)

let infer_report b (log, ans) =
  bprintf b "  weakening:\n";
  List.iter (fun e -> bprintf b "  %s\n" (wevent e)) log;
  match ans with
  | Inferred (w, sol, rep) ->
      bprintf b "  inferred: %s\n" (solution sol);
      bprintf b "  the program after substitution:\n%s\n" (wprog w);
      bprintf b "  rechecked by algorithm 1: %d obligations, %s\n" (List.length rep)
        (if all_proved rep then "all proved" else "NOT all proved")
  | IRefuted (ob, m) ->
      bprintf b "  refused at [%s]\n    %s\n    counter-model: %s\n" (label ob.ob_label) (obligation ob) (cmodel m)
  | IUndecided (ob, why) -> bprintf b "  undecided at [%s]\n    %s\n    %s\n" (label ob.ob_label) (obligation ob) why
  | IFailed why -> bprintf b "  failed: %s\n" why

let sum_state l = [ ("a", arr l); ("n", int (List.length l)); ("i", int 0); ("s", int 0) ]

let demo1 b =
  let w = sum_prog sum_pre in
  header b "1. The sum of an array";
  section b "the program with the invariant given: 0 ≤ i ∧ i ≤ n";
  bprintf b "%s\n" (wprog (number w));
  section b "the pass Known: the stable context of the loop";
  rtable b (main_Rs (number w));
  section b "the translation: the loop becomes the procedure loop.0";
  translation b w;
  section b "algorithm 1";
  report b (check_program prove w);
  List.iter (fun l -> run b ("on " ^ value (arr l)) w (sum_state l)) [ []; [ 1; 2; 3 ]; [ 5; -7; 11; 13 ] ];
  section b "without the precondition n = len a: R is empty";
  report_short b (check_program prove (sum_prog []));
  run b "with n = 2 on [1]" (sum_prog []) [ ("a", arr [ 1 ]); ("n", int 2); ("i", int 0); ("s", int 0) ];
  section b "the invariant as an unknown: true ∧ κ(n, i, s)";
  bprintf b "  Q = {%s}\n" (qualifiers sum_quals);
  infer_report b (infer prove (sum_open ftrue) (sum_template sum_quals));
  section b "an abstraction too coarse: Q without 0 ≤ i";
  bprintf b "  Q = {%s}\n" (qualifiers quals_no_lower);
  infer_report b (infer prove (sum_open ftrue) (sum_template quals_no_lower));
  section b "the same Q, the invariant 0 ≤ i written as the fixed part";
  infer_report b (infer prove (sum_open (FLe (TConst (zi 0), TVar "i"))) (sum_template quals_no_lower))

(* ---- 2. shortening through a second name ---- *)

let hst vs h = { hs_vars = List.map (fun (x, n) -> (x, zi n)) vs; hs_heap = List.map (fun (p, l) -> (zi p, List.map zi l)) h }

let demo2 b =
  header b "2. Shortening through a second name";
  section b "the triple: a and b are address names, two names may share an address";
  bprintf b "%s\n" (htriple pop_alias);
  section b "exercise 11: wp with the rule of pop, the cases of a against b";
  let h = hnumber pop_alias in
  let k = WGoal (LResult client_scope, h.h_post) in
  bprintf b "  the names under len after pop b: %s\n" (String.concat ", " (aliases "b" (hwp client_scope (match h.h_cmd with CSeq (_, CSeq (_, c)) -> c | c -> c) k)));
  bprintf b "  wp:\n%s\n" (wpf 4 (hwp client_scope h.h_cmd k));
  bprintf b "  flattened:\n";
  obligations b (heap_obligations h);
  section b "the runs: two addresses, one address";
  let s2 = hst [ ("n", 0); ("x", 0); ("a", 1); ("b", 2) ] [ (1, [ 5; 6; 7 ]); (2, [ 8 ]) ] in
  let s1 = hst [ ("n", 0); ("x", 0); ("a", 1); ("b", 1) ] [ (1, [ 5; 6; 7 ]) ] in
  bprintf b "  from %s\n    %s\n" (hstate s2) (hanswer (hrun pop_cmd s2));
  bprintf b "  from %s\n    %s\n" (hstate s1) (hanswer (hrun pop_cmd s1));
  section b "with a ≠ b, the difference solver alone: the hypothesis is dropped";
  bprintf b "%s\n" (htriple pop_safe);
  report_short b (check_heap prove pop_safe);
  section b "with a ≠ b split into a < b and b < a (Oracle/Neq.v)";
  report_with neq_verdict b (check_heap (neq_oracle prove) pop_safe);
  section b "without a ≠ b: refuted at the case a = b";
  let r = check_heap (neq_oracle prove) pop_alias in
  report_with neq_verdict b r;
  section b "the run of the counter-model: arrays of zeros of its lengths";
  (match r with
   | Ok l ->
       List.iter
         (fun (_, v) ->
           match v with
           | Refuted m ->
               let s = state_of_cmodel pop_alias m in
               bprintf b "  counter-model %s\n  state %s\n  admissible: %b\n  run: %s\n" (cmodel m) (hstate s)
                 (hadm pop_alias s) (hanswer (hrun pop_alias.h_cmd s))
           | _ -> ())
         l
   | Err _ -> ())

(* ---- 3. a loop whose wp is not linear ---- *)

let demo3 b =
  header b "3. A loop whose wp is not linear (exercise 4)";
  section b "the program";
  bprintf b "%s\n" (wprog (number mult_prog));
  section b "the pass Known";
  rtable b (main_Rs (number mult_prog));
  section b "the difference solver: x + m is outside its fragment";
  report b (check_program prove mult_prog);
  section b "the table of lemmas: the obligations of mult_valid, proved by lia in Rocq";
  List.iter (fun (e : lemma_entry) -> bprintf b "  %s: [%s] %s\n" e.lm_name (label e.lm_ob.ob_label) (obligation e.lm_ob))
    mult_table;
  section b "the solver first, the table on Unknown";
  report_with (lemma_verdict cert_lines) b (check_program (lemma_oracle mult_table prove) mult_prog);
  section b "the short form of the plan of the lecture is in no entry";
  let short =
    { ob_label = LResult "loop.0"; ob_hyps = [ FLe (TConst (zi 0), TVar "m"); FLe (TConst (zi 0), TVar "x") ];
      ob_goal = FLe (TConst (zi 0), TAdd (TVar "x", TVar "m")) }
  in
  bprintf b "  %s\n    %s\n" (obligation short) (lemma_verdict cert_lines 6 (lemma_oracle mult_table prove short))

(* ---- 4. exercise 1: both algorithms side by side ---- *)

let demo4 b =
  header b "4. Exercise 1: algorithms 1 and 2 side by side";
  let w = ex1_prog [ ex1_pre ] in
  let t = trace_of w in
  section b "the command";
  bprintf b "%s\n" (wprog t.trace_prog);
  section b "its translation";
  bprintf b "%s\n" (client t.trace_client);
  section b "algorithm 1: wp, by substitution";
  bprintf b "%s\n" (wpf 4 t.trace_wp);
  section b "algorithm 2: the index of the translation, with the names of let";
  bprintf b "%s\n" (wpf 4 t.trace_index);
  section b "the flat obligations: algorithm 1";
  obligations b t.trace_vcs;
  section b "the flat obligations: algorithm 2";
  obligations b t.trace_obs;
  section b "the verdicts: algorithm 1, then algorithm 2";
  report_short b (check_program prove w);
  report_short b (Ok (judge prove t.trace_obs));
  section b "under true: the else branch fails on both sides";
  report_short b (check_program prove (ex1_prog []));
  report_short b (Ok (judge prove (trans_obligations (number (ex1_prog [])))))

let all () =
  let b = Buffer.create 65536 in
  List.iter (fun d -> d b) [ demo1; demo2; demo3; demo4 ];
  Buffer.contents b
