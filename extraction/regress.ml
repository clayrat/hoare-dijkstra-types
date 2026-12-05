(* Regression tests of the extract: the output of the demonstrations
   against lecture10.expected, the answers the lecture relies on, every
   certificate and counter-model of the demonstrations checked on its
   obligation, the refusals of malformed input, the exact integers of
   Zarith beyond the machine int — in both evaluators and in the solver —
   and decimal and decimal_of, mapped to Zarith by Extract.v, against
   their definitions. *)
open Hoare
open Pretty

let failures = ref 0
let checks = ref 0

let expect name actual expected =
  incr checks;
  if actual <> expected then begin
    incr failures;
    Printf.printf "FAIL %s\n  expected: %s\n  actual:   %s\n" name expected actual
  end

let expect_true name b = expect name (string_of_bool b) "true"

let read_file path = In_channel.with_open_bin path In_channel.input_all

let fuel = zi 1000
let big e = Big_int_Z.power_int_positive_int 2 e

(* The demonstrations, verbatim. *)
let () =
  let actual = Demos.all () in
  let expected = read_file "lecture10.expected" in
  incr checks;
  if actual <> expected then begin
    incr failures;
    let a = String.split_on_char '\n' actual and e = String.split_on_char '\n' expected in
    let rec first i a e =
      match a, e with
      | x :: a', y :: e' -> if x = y then first (i + 1) a' e' else Printf.printf "FAIL demos: line %d\n  expected: %s\n  actual:   %s\n" i y x
      | x :: _, [] -> Printf.printf "FAIL demos: line %d\n  expected: <end>\n  actual:   %s\n" i x
      | [], y :: _ -> Printf.printf "FAIL demos: line %d\n  expected: %s\n  actual:   <end>\n" i y
      | [], [] -> ()
    in
    first 1 a e
  end

(* ---- the evidence of every verdict ---- *)

(* A certificate of the solver by check_cert, a counter-model by
   check_counter, on the obligation it stands with. *)
let evidence name (ob : obligation) = function
  | Proved c -> expect_true (name ^ ": the certificate") (check_cert ob c)
  | Refuted m -> expect_true (name ^ ": the counter-model") (check_counter m ob)
  | Unknown _ -> ()

(* After the split of disequalities: a certificate per part, in order. *)
let neq_evidence name (ob : obligation) = function
  | Proved cs ->
      let parts = neq_parts ob in
      expect_true (name ^ ": one certificate per part") (List.length parts = List.length cs);
      if List.length parts = List.length cs then
        List.iteri (fun i (p, c) -> expect_true (Printf.sprintf "%s: part %d" name (i + 1)) (check_cert p c))
          (List.combine parts cs)
  | Refuted m -> expect_true (name ^ ": the counter-model") (check_counter m ob)
  | Unknown _ -> ()

let all_evidence name ev = function
  | Ok l -> List.iteri (fun i (ob, v) -> ev (Printf.sprintf "%s, obligation %d" name i) ob v) l
  | Err e -> expect (name ^ ": checked") ("error: " ^ e) "a report"

let kinds = function
  | Ok l ->
      String.concat "; "
        (List.map (fun (_, v) -> match v with Proved _ -> "P" | Refuted _ -> "R" | Unknown _ -> "U") l)
  | Err e -> "error: " ^ e

let accepted_r r = accepted r

(* ---- 1. the sum ---- *)

let () =
  let w = sum_prog sum_pre in
  expect_true "sum accepted" (accepted_r (check_program prove w));
  all_evidence "sum" evidence (check_program prove w);
  expect "sum without n = len a: entry and bound refuted" (kinds (check_program prove (sum_prog []))) "R; P; R; P";
  all_evidence "sum without n = len a" evidence (check_program prove (sum_prog []));
  expect "R of the loop of the sum" (String.concat "; " (List.map (fun (lp, fs) -> lp ^ ": " ^ formulas fs) (main_Rs (number w))))
    "loop.0: n = len a";
  (match infer prove (sum_open ftrue) (sum_template sum_quals) with
   | _, Inferred (w', sol, rep) ->
       expect "inference: the solution" (solution sol) "κ := 0 ≤ i, i ≤ n";
       expect_true "inference: the program of the first half" (w' = number w);
       expect_true "inference: rechecked" (all_proved rep)
   | _ -> expect_true "inference: success" false);
  expect_true "inference without 0 ≤ i: refuted at the bound"
    (match infer prove (sum_open ftrue) (sum_template quals_no_lower) with
     | _, IRefuted (ob, m) -> ob.ob_label = LPre ("loop.0", "get", "rd.0") && check_counter m ob
     | _ -> false);
  expect_true "inference with the fixed part 0 ≤ i"
    (match infer prove (sum_open (FLe (TConst (zi 0), TVar "i"))) (sum_template quals_no_lower) with
     | _, Inferred (_, sol, _) -> solution sol = "κ := i ≤ n"
     | _ -> false);
  (* the runs, also with integers beyond the machine int *)
  let run l =
    let (_, p), cl = translate (number w) in
    let n = List.length l in
    evalFuel fuel p [ ("a", VArr l); ("n", VInt (zi n)); ("i", VInt (zi 0)); ("s", VInt (zi 0)) ] [] cl.cl_body
  in
  let s_of = function Value (_, st) -> (match List.assoc_opt "s" st with Some v -> value v | None -> "?") | a -> answer a in
  List.iter
    (fun l ->
      let l = List.map zi l @ [ big 70 ] in
      expect ("sum of " ^ ints l) (s_of (run l)) (zs (List.fold_left Big_int_Z.add_big_int (zi 0) l)))
    [ []; [ 1 ]; [ -3; 5; 8 ]; [ 7; -7; 7; -7 ] ];
  expect "sum [2^80; 2^80; -1]" (s_of (run [ big 80; big 80; zi (-1) ])) (zs (Big_int_Z.pred_big_int (big 81)))

(* ---- 2. shortening through a second name ---- *)

let () =
  expect "pop with a ≠ b, the solver alone" (kinds (check_heap prove pop_safe)) "P; P; U; P";
  expect "pop with a ≠ b, split" (kinds (check_heap (neq_oracle prove) pop_safe)) "P; P; P; P";
  all_evidence "pop with a ≠ b" neq_evidence (check_heap (neq_oracle prove) pop_safe);
  expect "pop without a ≠ b" (kinds (check_heap (neq_oracle prove) pop_alias)) "P; P; R; P";
  all_evidence "pop without a ≠ b" neq_evidence (check_heap (neq_oracle prove) pop_alias);
  expect "the names under len after pop b"
    (String.concat ", "
       (aliases "b" (hwp client_scope (CAssign ("x", WGet ("rd.0", "a", WSub (WVar "n", WNum (zi 1))))) (WGoal (LResult client_scope, ftrue)))))
    "a";
  (match check_heap (neq_oracle prove) pop_alias with
   | Ok [ _; _; (_, Refuted m); _ ] ->
       let s = state_of_cmodel pop_alias m in
       expect_true "the state of the counter-model is admissible" (hadm pop_alias s);
       expect_true "the state of the counter-model satisfies the precondition"
         (List.for_all (pevalb (fun _ _ -> false) (hval s)) pop_alias.h_pre);
       expect "the run of the counter-model" (hanswer (hrun pop_alias.h_cmd s))
         "Stuck: index 0 out of the bounds of [] (length 0)"
   | _ -> expect_true "pop without a ≠ b: refuted at a = b" false);
  (* addresses beyond the machine int: one address, two names *)
  let h l = [ (big 70, List.map zi l) ] in
  expect "pop through a second name at 2^70"
    (hanswer (hrun pop_cmd { hs_vars = [ ("n", zi 0); ("x", zi 0); ("a", big 70); ("b", big 70) ]; hs_heap = h [ 1; 2 ] }))
    "Stuck: index 1 out of the bounds of [1] (length 1)";
  expect "pop at 2^70 and 2^70 + 1"
    (hanswer
       (hrun pop_cmd
          { hs_vars = [ ("n", zi 0); ("x", zi 0); ("a", big 70); ("b", Big_int_Z.succ_big_int (big 70)) ];
            hs_heap = h [ 1; 2 ] @ [ (Big_int_Z.succ_big_int (big 70), [ big 80 ]) ] }))
    ("Done: n = 2, x = 2, a = " ^ zs (big 70) ^ ", b = " ^ zs (Big_int_Z.succ_big_int (big 70)) ^ "; heap " ^ zs (big 70)
   ^ " ↦ [1; 2], " ^ zs (Big_int_Z.succ_big_int (big 70)) ^ " ↦ []");
  (* a ≠ b, a = b ⊢ false: Unknown alone, two cycles split *)
  let ab =
    { ob_label = LResult "t"; ob_hyps = [ FNot (FEq (TVar "a", TVar "b")); FEq (TVar "a", TVar "b") ];
      ob_goal = FAtom (BConst false) }
  in
  expect "a ≠ b, a = b ⊢ false alone" (verdict_short (prove ab)) ("Unknown: " ^
    "after the elimination of equalities: the model of the fragment does not falsify the obligation (a dropped hypothesis)");
  neq_evidence "a ≠ b, a = b ⊢ false split" ab (neq_oracle prove ab);
  expect_true "a ≠ b, a = b ⊢ false split: proved" (is_proved (neq_oracle prove ab))

(* ---- 3. the lemma ---- *)

let () =
  expect "mult: the solver" (kinds (check_program prove mult_prog)) "P; P; U";
  let r = check_program (lemma_oracle mult_table prove) mult_prog in
  expect_true "mult: accepted with the table" (accepted_r r);
  expect "mult: the marks of the lemma"
    (match r with
     | Ok l -> string_of_int (List.length (List.filter (fun (_, v) -> match v with Proved (Inr _) -> true | _ -> false) l))
     | Err e -> e)
    "1";
  (match r with
   | Ok l ->
       List.iteri
         (fun i (ob, v) ->
           match v with
           | Proved (Inl c) -> expect_true (Printf.sprintf "mult: certificate %d" i) (check_cert ob c)
           | Proved (Inr name) ->
               expect_true (Printf.sprintf "mult: the lemma %s is an entry" name)
                 (List.exists (fun (e : lemma_entry) -> e.lm_ob = ob && e.lm_name = name) mult_table)
           | _ -> ())
         l
   | Err _ -> ());
  expect "mult: the entries of the table" (string_of_int (List.length mult_table)) "3"

(* ---- 4. exercise 1 and the other programs of the main line ---- *)

let () =
  let w = ex1_prog [ ex1_pre ] in
  expect "exercise 1, algorithm 1" (kinds (check_program prove w)) "P; P";
  expect "exercise 1, algorithm 2" (kinds (Ok (judge prove (trans_obligations (number w))))) "P; P";
  expect "exercise 1 under true, algorithm 1" (kinds (check_program prove (ex1_prog []))) "P; R";
  expect "exercise 1 under true, algorithm 2" (kinds (Ok (judge prove (trans_obligations (number (ex1_prog [])))))) "P; R";
  all_evidence "exercise 1 under true" evidence (check_program prove (ex1_prog []));
  all_evidence "exercise 1 under true, algorithm 2" evidence (Ok (judge prove (trans_obligations (number (ex1_prog [])))));
  let len_is a n = FEq (TLen a, TConst (zi n)) in
  expect "the read" (kinds (check_program prove (read_prog [ FLt (TConst (zi 0), TLen "a") ] (FEq (TVar "y", TConst (zi 0))))))
    "P; P";
  expect "the read without 0 < len a" (kinds (check_program prove (read_prog [] (FEq (TVar "y", TConst (zi 0)))))) "R; P";
  expect "call p behind {0 < len a}" (kinds (check_program prove (call_prog p_pop [ len_is "a" 2 ] (len_is "a" 1))))
    "P; P; P; P";
  expect_true "drain accepted" (accepted_r (check_program prove (procloop_prog [] (len_is "a" 0))))

(* ---- decimal and decimal_of: Zarith (Extract.v) against their definitions ---- *)

(* The definitions decimal_unary and decimal_of_unary are linear in the
   number: they are compared on small numbers and on malformed strings;
   beyond them, the round trip, a leading zero and the names of the
   review. *)
let () =
  let opt = function Some n -> "Some " ^ zs n | None -> "None" in
  let bad = List.filter (fun n -> decimal n <> decimal_unary n) (List.init 2001 zi) in
  expect "decimal against its definition, 0 … 2000" (String.concat ", " (List.map zs bad)) "";
  let strings =
    [ ""; "0"; "00"; "007"; "42"; "1000"; "2000"; "1a"; "a1"; "-1"; "+1"; "1_0"; " 1"; "1 "; "0x10"; "1e3"; "٣"; "4\000"; "." ]
  in
  let bad = List.filter (fun s -> opt (decimal_of s) <> opt (decimal_of_unary s)) strings in
  expect "decimal_of against its definition" (String.concat ", " (List.map (Printf.sprintf "%S") bad)) "";
  expect "decimal 2^70" (decimal (big 70)) "1180591620717411303424";
  expect "decimal_of (decimal 2^70)" (opt (decimal_of (decimal (big 70)))) ("Some " ^ zs (big 70));
  expect "decimal_of 00 2^70" (opt (decimal_of ("00" ^ zs (big 70)))) ("Some " ^ zs (big 70));
  expect "tmp_name 10^7" (tmp_name (zi 10_000_000)) "tmp.10000000";
  expect_true "let_ok of tmp.10000000" (let_ok MTrans "tmp.10000000")

(* ---- malformed input is refused ---- *)

let () =
  let err r = match r with Err e -> e | Ok _ -> "accepted" in
  let dxy = [ ("x", TyInt); ("y", TyInt) ] in
  let prog c = { w_delta = dxy; w_procs = []; w_pre = []; w_main = c; w_post = ftrue } in
  let ddx = [ ("a", TyArr); ("x", TyInt) ] in
  expect "a read in a condition"
    (err (check_program prove { (prog CSkip) with w_delta = ddx;
                                                  w_main = CIf (WEq (WGet ("", "a", WNum (zi 0)), WNum (zi 0)), CSkip, CSkip) }))
    "a read in a condition";
  expect "an undeclared variable" (err (check_program prove (prog (CAssign ("x", WVar "z"))))) "not a state variable: z";
  expect "modifies"
    (err (check_program prove { (prog CSkip) with w_procs = [ { pr_name = "p"; pr_pre = []; pr_post = ftrue; pr_mod = []; pr_body = CAssign ("x", WNum (zi 1)) } ];
                                                  w_main = CCall ("", "p") }))
    "modifies";
  let ht c = { h_vars = [ "n"; "x" ]; h_addrs = [ "a"; "b" ]; h_pre = []; h_cmd = c; h_post = ftrue } in
  expect "heap: a loop" (err (check_heap prove (ht (CWhile ("", "", WLt (WVar "n", WNum (zi 0)), ftrue, CSkip)))))
    "a loop in the heap variant";
  expect "heap: an address name assigned" (err (check_heap prove (ht (CAssign ("a", WNum (zi 0))))))
    "an address name is immutable: a";
  expect "heap: pop of an integer" (err (check_heap prove (ht (CPop "n")))) "not an address name: n"

let () =
  Printf.printf "%d checks, %d failures\n" !checks !failures;
  if !failures > 0 then exit 1
