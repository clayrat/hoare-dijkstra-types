(* The examples of the lecture, in the syntax of the extract, which the
   differential test (diff.ml) and the comparison with SMT solvers
   (smtcheck.ml) both go over.

   The examples are those exported under "Examples" in
   extraction/Extract.v, with the pre- and postconditions of Tests.v
   where an example takes them as arguments, and the inputs of Tests.v,
   written here as Tests.v writes them in Rocq. *)

(* Zarith's Z, before the extract's own module Z hides it. *)
module Big = Z

open Hoare

(* ---- writing values of the extract ---- *)

let z = Big.of_int
let c k = TConst (z k)
let v x = TVar x
let num k = ANum (z k)
let fn name params ret body = { fd_name = name; fd_params = params; fd_ret = ret; fd_body = body }
let hc ?(ghost = []) pre post md = { hc_ghost = ghost; hc_pre = pre; hc_post = post; hc_mod = md }
let wprog delta procs pre main post = { w_delta = delta; w_procs = procs; w_pre = pre; w_main = main; w_post = post }
let proc name pre post md body = { pr_name = name; pr_pre = pre; pr_post = post; pr_mod = md; pr_body = body }
let htriple vars addrs pre cmd post = { h_vars = vars; h_addrs = addrs; h_pre = pre; h_cmd = cmd; h_post = post }
let while_ b inv body = CWhile ("", "", b, inv, body)
let get a i = WGet ("", a, i)
(* CSeq nested to the right, as Tests.v writes it. *)
let rec rseq = function [] -> CSkip | [ c' ] -> c' | c' :: cs -> CSeq (c', rseq cs)

let rec firstn n l = match l with x :: l' when n > 0 -> x :: firstn (n - 1) l' | _ -> []

(* ---- the examples of the lecture (Examples/, Tests.v) ---- *)

(* The read (ReadCall.v) under the pre- and postcondition of Tests.v. *)
let read_pre = [ FLt (c 0, TLen "a") ]
let read_post = FEq (v "y", c 0)

(* The call (ReadCall.v): behind {⊤} p {⊤} the body is refuted. *)
let call_true = call_prog p_true [] (FLe (c 0, TLen "a"))

(* A procedure with a loop (ProcLoop.v), as in Tests.v; and with [x]
   kept across the call. *)
let drain_prog = procloop_prog [] (FEq (TLen "a", c 0))

let drain_keeps_x =
  procloop_prog [ FEq (v "x", c 5) ] (FAnd (FEq (TLen "a", c 0), FEq (v "x", c 5)))

(* The numbering pass: the procedures first, the index of a read before
   the read (Tests.v). *)
let num_demo =
  wprog read_delta
    [ proc "q" [] ftrue [ "x" ] (CAssign ("x", get "a" (get "a" (WNum (z 0))))) ]
    []
    (CSeq (CCall ("", "q"), CSeq (CAssign ("y", get "a" (WNum (z 1))), CCall ("", "q"))))
    ftrue

(* [a[i] := 5; pop a] against [len a = 0] (Tests.v). *)
let dAI = [ ("a", TyArr); ("i", TyInt) ]

let set_prog phi =
  wprog dAI [] phi (CSeq (CSet ("a", WVar "i", WNum (z 5)), CPop "a")) (FEq (TLen "a", c 0))

let set_pre = [ FLe (c 0, v "i"); FLt (v "i", TLen "a"); FEq (TLen "a", c 1) ]

(* Nested loops in the main command (Tests.v). *)
let nested_cmd =
  while_
    (WLt (WVar "i", WVar "n"))
    (FLe (c 0, v "i"))
    (CSeq
       ( CAssign ("j", WNum (z 0)),
         CSeq
           ( while_ (WLt (WVar "j", WVar "i")) (FLe (c 0, v "j")) (CAssign ("j", WAdd (WVar "j", WNum (z 1)))),
             CAssign ("i", WAdd (WVar "i", WNum (z 1))) ) ))

let nested_main = wprog [ ("n", TyInt); ("i", TyInt); ("j", TyInt) ] [] [ FLe (c 0, v "n") ] nested_cmd ftrue

(* Nested loops in a procedure: the inner loop gets gh.a through its R
   (Tests.v). *)
let nested_body =
  while_
    (WLt (WNum (z 0), WLen "a"))
    (FLe (TLen "a", TLen (old_name "a")))
    (CSeq
       ( CAssign ("i", WNum (z 0)),
         CSeq (while_ (WLt (WVar "i", WNum (z 2))) (FLe (c 0, v "i")) (CAssign ("i", WAdd (WVar "i", WNum (z 1)))), CPop "a") ))

let nested_proc = proc "f" [] (FLe (TLen "a", TLen (old_name "a"))) [ "a"; "i" ] nested_body
let nested_prog = wprog dAI [ nested_proc ] [] (CCall ("", "f")) ftrue

(* [if i = n then skip else x := a[i]] (Tests.v, stage 8). *)
let dANI = [ ("a", TyArr); ("n", TyInt); ("i", TyInt); ("x", TyInt) ]

let neq_prog phi =
  wprog dANI [] phi (CIf (WEq (WVar "i", WVar "n"), CSkip, CAssign ("x", get "a" (WVar "i")))) ftrue

let neq_pre = [ FEq (v "n", TLen "a"); FLe (c 0, v "i"); FLe (v "i", v "n") ]

(* More of the same kinds: an array assigned from another; a loop that
   calls a procedure, so that its copies come from the modifies of the
   procedure; two procedures calling each other; an empty loop with the
   invariant false, whose known facts end with false. *)
let array_copy =
  wprog [ ("a", TyArr); ("b", TyArr) ] [] [ FLt (c 0, TLen "b") ] (CSeq (CAssign ("a", WVar "b"), CPop "a"))
    (FEq (TLen "a", TSub (TLen "b", c 1)))

let loop_call =
  let inc = proc "inc" [] (FEq (v "x", TAdd (v (old_name "x"), c 1))) [ "x" ] (CAssign ("x", WAdd (WVar "x", WNum (z 1)))) in
  wprog [ ("x", TyInt); ("n", TyInt) ] [ inc ] [ FEq (v "x", c 0); FLe (c 0, v "n") ]
    (while_ (WLt (WVar "x", WVar "n")) (FLe (v "x", v "n")) (CCall ("", "inc")))
    (FEq (v "x", v "n"))

let mutual =
  let even = proc "even" [ FLe (c 0, v "k") ] (FEq (v "k", c 0)) [ "k" ]
      (CIf (WEq (WVar "k", WNum (z 0)), CSkip, CSeq (CAssign ("k", WSub (WVar "k", WNum (z 1))), CCall ("", "odd")))) in
  let odd = proc "odd" [ FLe (c 0, v "k") ] (FEq (v "k", c 0)) [ "k" ]
      (CIf (WEq (WVar "k", WNum (z 0)), CSkip, CSeq (CAssign ("k", WSub (WVar "k", WNum (z 1))), CCall ("", "even")))) in
  wprog [ ("k", TyInt) ] [ even; odd ] [ FLe (c 0, v "k") ] (CCall ("", "even")) (FEq (v "k", c 0))

let loop_false = wprog [ ("i", TyInt) ] [] [] (while_ (WLt (WVar "i", WVar "i")) ffalse CSkip) ftrue

(* Not of the lecture: an order the passes must keep, and a condition
   with ≤, which no example of the lecture has.  The two branches know
   x = 0 and y = 0 in two orders, and the facts at the first loop
   are those of the first branch, in its order (the intersection of
   Known); the second loop writes x, y, x, and its modifies keeps the
   last occurrence of x (nodup). *)
let orders =
  let assign x k = CAssign (x, WNum (z k)) in
  let incr_i = CAssign ("i", WAdd (WVar "i", WNum (z 1))) in
  let i_lt_n = WLt (WVar "i", WVar "n") in
  wprog
    [ ("x", TyInt); ("y", TyInt); ("i", TyInt); ("n", TyInt) ]
    [] []
    (rseq
       [ CIf (WLe (WVar "i", WVar "n"), rseq [ assign "x" 0; assign "y" 0 ], rseq [ assign "y" 0; assign "x" 0 ]);
         while_ i_lt_n ftrue incr_i;
         while_ i_lt_n (FEq (v "x", c 0)) (rseq [ assign "x" 1; assign "y" 1; assign "x" 0; incr_i ]) ])
    (FEq (v "x", c 0))

let programs : (string * wprog) list =
  [ ("read", read_prog read_pre read_post);
    ("read without 0 < len a", read_prog [] read_post);
    ("call behind p_pop", call_prog p_pop [ FEq (TLen "a", c 2) ] (FEq (TLen "a", c 1)));
    ("call behind p_true", call_true);
    ("exercise 1", ex1_prog [ ex1_pre ]);
    ("exercise 1 under true", ex1_prog []);
    ("sum", sum_prog sum_pre);
    ("sum without n = len a", sum_prog []);
    ("sum with the invariant true", sum_open ftrue);
    ("sum with the invariant 0 ≤ i", sum_open (FLe (c 0, v "i")));
    ("sum with the invariant true, without n = len a", wprog dS [] [] (sum_cmd_with ftrue) sum_post);
    ("drain", drain_prog);
    ("drain, x kept", drain_keeps_x);
    ("mult", mult_prog);
    ("numbering", num_demo);
    ("a[i] := 5; pop a", set_prog set_pre);
    ("a[i] := 5; pop a under true", set_prog []);
    ("nested loops", nested_main);
    ("nested loops in a procedure", nested_prog);
    ("if i = n then skip else x := a[i]", neq_prog neq_pre);
    ("if i = n then skip else x := a[i], without i ≤ n", neq_prog (firstn 2 neq_pre));
    ("a := b; pop a", array_copy);
    ("a loop calling a procedure", loop_call);
    ("two procedures calling each other", mutual);
    ("while i < i inv false", loop_false);
    ("facts and writes in two orders", orders) ]

(* Triples of the heap (Pop.v, Tests.v): demonstration 2 with and
   without a ≠ b and with a < b; the check from [if a = b]; two names
   under len after pop; no congruence outside pop; two pops through two
   names; a write seen through another name. *)
let pop_guarded = htriple [ "n"; "x" ] [ "a"; "b" ] nonempty (CIf (WEq (WVar "a", WVar "b"), CSkip, pop_cmd)) ftrue

let nine_branches =
  htriple [ "x"; "y" ] [ "a"; "b"; "c" ] []
    (CSeq (CPop "c", CSeq (CAssign ("x", get "a" (WNum (z 0))), CAssign ("y", get "b" (WNum (z 0))))))
    ftrue

let no_congruence =
  htriple [ "x" ] [ "a"; "c" ] [ FEq (v "a", v "c"); FLt (c 0, TLen "a") ] (CAssign ("x", get "c" (WNum (z 0)))) ftrue

let two_pops = htriple [ "n" ] [ "a"; "b" ] nonempty (CSeq (CPop "b", CPop "a")) ftrue

let write_alias =
  htriple [ "x" ] [ "a"; "b" ] [ FLt (c 0, TLen "a"); FLt (c 0, TLen "b") ]
    (CIf (WEq (WVar "a", WVar "b"), CSeq (CSet ("a", WNum (z 0), WNum (z 9)), CAssign ("x", get "b" (WNum (z 0)))), CSkip))
    (FLe (c 0, TLen "b"))

let heap_triples : (string * htriple) list =
  [ ("pop_safe", pop_safe);
    ("pop_alias", pop_alias);
    ("pop under a < b", pop_triple [ FLt (v "a", v "b") ]);
    ("pop from if a = b", pop_guarded);
    ("nine branches", nine_branches);
    ("no congruence", no_congruence);
    ("two pops", two_pops);
    ("a write through an alias", write_alias) ]

(* Programs with a state checked by algorithm 2 directly (Tests.v,
   stages 2 and 3): the mode, Δ, the contracts, the procedures and a
   client if any. *)
type anf = { a_name : string; a_mode : mode; a_delta : senv; a_spec : hspec; a_prog : prog; a_client : client option }

let dA = [ ("a", TyArr); ("x", TyInt) ]

let pop_def = fn "p" [] TyUnit (ERead ("t", "a", EPrim ("u", PPop, [ AVar "t" ], EWrite ("a", AVar "u", ERet AUnit))))

let twice_def =
  fn "twice" [] TyInt
    (ECall ("r1", "p", [], [], ECall ("r2", "p", [], [], ERead ("t", "a", EPrim ("n", PLength, [ AVar "t" ], ERet (AVar "n"))))))

let pp = [ pop_def; twice_def ]
let c_pop = hc [ FLt (c 0, TLen "a") ] (FEq (TLen "a", TSub (TLen "old.a", c 1))) [ "a" ]
let c_true xs = hc [] ftrue xs

let c_twice lo =
  hc [ FLe (c lo, TLen "a") ] (FAnd (FEq (v nu, TLen "a"), FEq (TLen "a", TSub (TLen "old.a", c 2)))) [ "a" ]

let sp_pp lo = [ ("p", c_pop); ("twice", c_twice lo) ]

let drain_def =
  fn "drain" [] TyUnit
    (ERead
       ( "t",
         "a",
         EPrim
           ( "n",
             PLength,
             [ AVar "t" ],
             EIf
               ( CCmp (CLt, num 0, AVar "n"),
                 EPrim ("u", PPop, [ AVar "t" ], EWrite ("a", AVar "u", ECall ("r", "drain", [], [], ERet AUnit))),
                 ERet AUnit ) ) ))

let sp_drain = [ ("drain", hc [] (FEq (TLen "a", c 0)) [ "a" ]) ]

let cl_drain =
  { cl_pre = [ FEq (v "x", c 5) ]; cl_body = ECall ("r", "drain", [], [], ERet AUnit);
    cl_post = FAnd (FEq (TLen "a", c 0), FEq (v "x", c 5)) }

let loop0_def =
  fn "loop.0" [] TyUnit
    (ERead
       ( "t",
         "a",
         EPrim
           ( "n",
             PLength,
             [ AVar "t" ],
             EIf
               ( CCmp (CLt, num 0, AVar "n"),
                 EPrim ("u", PPop, [ AVar "t" ], EWrite ("a", AVar "u", ECall ("cl.1", "loop.0", [], [ GGh "a" ], ERet AUnit))),
                 ERet AUnit ) ) ))

let f_def = fn "f" [] TyUnit (ECall ("cl.0", "loop.0", [], [ GOld "a" ], ERet AUnit))
let bound g = FLe (TLen "a", TLen g)
let sp_ghost g = [ ("loop.0", hc ~ghost:[ ("gh.a", TyArr) ] [ bound g ] (bound g) [ "a" ]); ("f", hc [] (bound "old.a") [ "a" ]) ]

(* The procedure of a loop with the ghost parameter gh.a, called with
   old.a and with gh.a (Tests.v, stage 2). *)
let loop0 = fn "loop.0" [] TyUnit (ERet AUnit)

let sp_loop =
  [ ("loop.0", hc ~ghost:[ ("gh.a", TyArr) ] [ FEq (TLen "a", TLen "gh.a") ] ftrue []);
    ("loop.1", hc ~ghost:[ ("gh.a", TyArr) ] [] ftrue [ "a" ]);
    ("f", hc [ FLt (c 0, TLen "a") ] ftrue [ "a" ]) ]

let ghost_caller f g =
  fn f [] TyUnit
    (ERead ("t", "a", EPrim ("u", PPop, [ AVar "t" ], EWrite ("a", AVar "u", ECall ("cl.0", "loop.0", [], [ g ], ERet AUnit)))))

let ghost_prog = [ loop0; ghost_caller "f" (GOld "a"); ghost_caller "loop.1" (GGh "a") ]

(* Exercise 1 translated by hand (Tests.v, stage 2). *)
let ex1 =
  ERead
    ( "t0",
      "x",
      EPrim
        ( "t1",
          PAdd,
          [ AVar "t0"; num 1 ],
          EWrite
            ( "x",
              AVar "t1",
              ERead
                ( "t2",
                  "x",
                  EIf
                    ( CCmp (CLt, num 0, AVar "t2"),
                      ERead ("t3", "x", EWrite ("y", AVar "t3", ERet AUnit)),
                      EWrite ("y", num 0, ERet AUnit) ) ) ) ) )

(* A client of p (Tests.v, stage 2): x outside modifies keeps its name. *)
let client_p =
  { cl_pre = [ FLe (c 1, TLen "a"); FEq (v "x", c 5) ]; cl_body = ECall ("r", "p", [], [], ERet AUnit);
    cl_post = FAnd (FLe (c 0, TLen "a"), FEq (v "x", c 5)) }

let anf_examples =
  let a name m delta sp p cl = { a_name = name; a_mode = m; a_delta = delta; a_spec = sp; a_prog = p; a_client = cl } in
  [ a "p and twice from 2 ≤ len a" MUser dA (sp_pp 2) pp None;
    a "p and twice from 1 ≤ len a" MUser dA (sp_pp 1) pp None;
    a "drain" MUser dA sp_drain [ drain_def ] None;
    a "a client of drain" MUser dA sp_drain [ drain_def ] (Some cl_drain);
    a "loop.0 with gh.a" MTrans dA (sp_ghost "gh.a") [ loop0_def; f_def ] None;
    a "ghost arguments old.a and gh.a" MTrans dA sp_loop ghost_prog None;
    a "exercise 1 by hand" MUser dXY [] [] (Some { cl_pre = [ ex1_pre ]; cl_body = ex1; cl_post = ex1_post });
    a "exercise 1 by hand under true" MUser dXY [] [] (Some { cl_pre = []; cl_body = ex1; cl_post = ex1_post });
    a "a client of p" MUser dA [ ("p", c_pop) ] [ pop_def ] (Some client_p);
    a "a client of p, x in modifies" MUser dA [ ("p", hc c_pop.hc_pre c_pop.hc_post [ "a"; "x" ]) ] [ pop_def ]
      (Some client_p);
    a "p behind {⊤} p {⊤}" MUser dA [ ("p", c_true [ "a" ]) ] [ pop_def ] None ]
