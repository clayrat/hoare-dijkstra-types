(* The differential test: the native reference (native_*.ml) against
   the extract on every example of the lecture and the inputs of
   Tests.v.

   - The explanations of harness.ml: two values that print alike are
     told apart.
   - Names: classify and the predicates of binding on names of every
     form, and the names the generators make.
   - Algorithm 2 on programs written by hand (Tests.v, stages 1–3): the
     checker in both modes, accepting and refusing, with the same error
     strings; the scopes of the contracts and modifies; the generator
     and the index; check_prog and check_client.
   - Every WHILE program: the numbered program; the tables of Known
     (main_Rs, proc_Rs); vc_obligations, with R and without; the
     translation (contracts, procedures, client); trans_obligations; the
     trace of both algorithms (wp and the index); program_ok; the
     reports of check_program, check_triple and check_procs with prove,
     with neq_oracle prove, with lemma_oracle mult_table prove and over
     the split; algorithm 2 on the translation.
   - Malformed WHILE programs: refused by both, with the same error
     string, the one expected.
   - The oracles over an oracle on obligations of their own: the parts,
     the verdicts, the lookup in the table; the table against the native
     obligations of demonstration 3.
   - The heap: the numbered triple, ty_heap, hwp, aliases,
     heap_obligations, check_heap with prove and with the split; the
     states of the counter-models of either side, their admissibility,
     the precondition there, and the runs from them; the runs of
     Tests.v; the refusals of Tests.v.

   A report is compared as it is: the obligations equal after
   translation, the verdicts of the same kind (the name of a lemma
   included), the evidence of each verdict checked on the obligation it
   stands with — a certificate of the extract by check_cert (over the
   split: one per part, against the parts; a lemma: its entry found by
   lookup), a counter-model of either side by both sides.  Where Tests.v
   states an outcome, the kind is checked against it too: two sides that
   agree on a wrong answer would pass the comparison.

   The verdicts come from the two difference solvers of lecture 9, which
   are not the same function: the native one decides more by the order
   in which it eliminates equalities.  Where they differ, on one
   obligation of algorithm 2 on the translation of demonstration 3,
   Unknown for the extract and Proved natively, the divergence is listed
   ([divergences]), printed, and checked to occur; any other is a
   failure.

   The native reference has its own syntax and does not see the
   extract.  The bridge (bridge.ml) translates the values of the extract
   into the native syntax, and the counter-models and the states in both
   directions; the results are compared in the native syntax.  The
   examples are in examples.ml; the frame of the checks is harness.ml,
   whose printers show, for a comparison that fails, where the two
   values first differ, as constructors where both print alike. *)
(* Zarith's Z, before the extract's own module Z hides it. *)
module Big = Z

open Hoare
module N = Bridge.N
open Bridge
open Examples
open Harness

let x_ok = function Ok _ -> true | Err _ -> false
let x_err = function Ok _ -> "" | Err e -> e

(* ---- oracles, on both sides ---- *)

(* An oracle of the extract and its native counterpart, the kinds of
   their verdicts, and the check of a certificate of the extract on its
   obligation. *)
type ('c, 'd) oracles = {
  o_name : string;
  xo : obligation -> 'c verdict;
  no : N.obligation -> 'd N.verdict;
  xk : 'c verdict -> Kind.t;
  nk : 'd N.verdict -> Kind.t;
  xc : obligation -> 'c -> bool;
}

let lkind_x = function
  | Proved (Inl _) -> Kind.Proved
  | Proved (Inr name) -> Kind.Lemma name
  | Refuted _ -> Kind.Refuted
  | Unknown _ -> Kind.Unknown

let lkind_n = function
  | N.Proved (N.Inner _) -> Kind.Proved
  | N.Proved (N.Lemma name) -> Kind.Lemma name
  | N.Refuted _ -> Kind.Refuted
  | N.Unknown _ -> Kind.Unknown

(* Over the split: one certificate per part, each checked on its part. *)
let neq_cert ob cs =
  let parts = neq_parts ob in
  List.length parts = List.length cs && List.for_all2 check_cert parts cs

(* A lemma: its entry, under that name, found by lookup. *)
let lemma_cert inner ob = function
  | Inl c -> inner ob c
  | Inr name -> ( match lookup mult_table ob with Some e -> e.lm_name = name | None -> false)

let ntable = n_table mult_table

let o_prove = { o_name = "prove"; xo = prove; no = N.prove; xk = kind_x; nk = kind_n; xc = check_cert }

let o_neq =
  { o_name = "neq_oracle prove"; xo = neq_oracle prove; no = N.neq_oracle N.prove; xk = kind_x; nk = kind_n; xc = neq_cert }

let o_lemma =
  { o_name = "lemma_oracle mult_table prove"; xo = lemma_oracle mult_table prove; no = N.lemma_oracle ntable N.prove;
    xk = lkind_x; nk = lkind_n; xc = lemma_cert check_cert }

let o_lemma_neq =
  { o_name = "lemma_oracle mult_table (neq_oracle prove)"; xo = lemma_oracle mult_table (neq_oracle prove);
    no = N.lemma_oracle ntable (N.neq_oracle N.prove); xk = lkind_x; nk = lkind_n; xc = lemma_cert neq_cert }

type each = { each : 'c 'd. ('c, 'd) oracles -> unit }

let all_oracles e = e.each o_prove; e.each o_neq; e.each o_lemma; e.each o_lemma_neq
let both_oracles e = e.each o_prove; e.each o_neq

(* The known divergences of the two solvers of lecture 9, the difference
   solver of Rocq (in the extract) and the native one (liquid_native.ml),
   on the same obligation: the check, the position of the obligation in
   its report, the kind of the extract, the native kind.  Both solvers
   are sound; they differ in what the elimination of equalities reaches.
   Rocq solves an equality for its first node in the order of the terms
   (Solver/Elim.v), the native solver for the first in the order of its
   maps.  In the body of loop.0 of demonstration 3, algorithm 2 has the
   hypotheses tmp.2 = x, tmp.3 = m, tmp.4 = tmp.2 + tmp.3 and the goal
   0 ≤ tmp.4: Rocq eliminates tmp.4 := x + m and is left with
   0 ≤ x + m, outside the difference fragment (Unknown, as for the
   third obligation of algorithm 1, the one of mult_valid); the native
   solver eliminates tmp.2 := x, m := tmp.3 and then tmp.3 := tmp.4 − x,
   and 0 ≤ tmp.4 − x, 0 ≤ x ⊢ 0 ≤ tmp.4 is in the difference fragment
   (Proved; z3 and cvc5 agree, make smt).  A divergence listed here is
   checked to occur, and any other is a failure. *)
let divergences =
  [ ("mult: check_prog of the translation, prove", 0, Kind.Unknown, Kind.Proved);
    ("mult: check_prog of the translation, neq_oracle prove", 0, Kind.Unknown, Kind.Proved) ]

let diverged = ref []

(* The obligations with their verdicts, of the extract [xs] and the
   native ones [ns], as a report gives them.  Nothing is decided again:
   a report that pairs an obligation with a verdict not its own fails
   here. *)
let compare_verdicts name o (xs : (obligation * 'c verdict) list) (ns : (N.obligation * 'd N.verdict) list) =
  equal T.obligations (name ^ ": the obligations") (List.map (fun (ob, _) -> n_obligation ob) xs) (List.map fst ns);
  if List.length xs = List.length ns then
    List.iteri
      (fun i ((ob, vx), (ob', vn)) ->
        let tag = Printf.sprintf "%s: obligation %d" name i in
        let kx = o.xk vx and kn = o.nk vn in
        let kinds = Kind.to_string kx ^ " / " ^ Kind.to_string kn in
        if kx <> kn && List.mem (name, i, kx, kn) divergences then begin
          diverged := (name, i, kx, kn) :: !diverged;
          Printf.printf "known divergence of the solvers of lecture 9: %s: %s\n" tag kinds
        end
        else check (tag ^ ": verdict " ^ kinds) (kx = kn);
        (match vx with
         | Proved c -> check (tag ^ ": the extract's certificate") (o.xc ob c)
         | Refuted m ->
             check (tag ^ ": the extract's model, by the extract") (check_counter m ob);
             check_natively (tag ^ ": the extract's model, natively") (fun () -> N.falsifies (n_cmodel m) ob')
         | Unknown _ -> ());
        match vn with
        | N.Refuted m ->
            check_natively (tag ^ ": the native model, natively") (fun () -> N.falsifies m ob');
            check (tag ^ ": the native model, by the extract") (check_counter (x_cmodel m) ob)
        | N.Proved _ | N.Unknown _ -> ())
      (List.combine xs ns)

(* A check of either side, accepted by both with the same report, or
   refused by both with one error string. *)
let compare_checked name o xr nf =
  Option.iter
    (fun (nr : (_, string) Stdlib.result) ->
      match xr, nr with
      | Ok xs, Stdlib.Ok ns -> compare_verdicts name o xs ns
      | Err e, Stdlib.Error e' -> check (name ^ ": refused by both: " ^ e ^ " / " ^ e') (e = e')
      | Ok _, Stdlib.Error e -> check (name ^ ": refused natively only: " ^ e) false
      | Err e, Stdlib.Ok _ -> check (name ^ ": refused by the extract only: " ^ e) false)
    (natively name nf)

(* The kinds of a report of the extract, or its error; as printed. *)
let kinds o = function Ok l -> Stdlib.Ok (List.map (fun (_, v) -> o.xk v) l) | Err e -> Stdlib.Error e

let show_kinds = function
  | Stdlib.Ok ks -> String.concat " " (List.map Kind.to_string ks)
  | Stdlib.Error e -> "Err " ^ e

(* ---- the explanations of harness.ml ---- *)

(* Two values that differ but once printed alike: the explanation of a
   failure tells them apart, by the grouping of a sequence and by the
   constructors under a form both print as. *)
let () =
  let explains name t x n lines = equal ~sides:("explained", "expected") T.strs ("explanation: " ^ name) (T.explain t x n) lines in
  explains "a sequence nested to the left and to the right" T.cmd
    (N.CSeq (N.CSeq (N.CSkip, N.CSkip), N.CSkip))
    (N.CSeq (N.CSkip, N.CSeq (N.CSkip, N.CSkip)))
    [ "the extract: (skip; skip); skip"; "natively:    skip; skip; skip" ];
  explains "a κ and a boolean of one name" T.formula (N.FKappa ("k", [])) (N.FAtom (N.BVar "k"))
    [ "both print as k; as constructors:"; "the extract: FKappa (\"k\", [])"; "natively:    FAtom (BVar \"k\")" ]

(* ---- names ---- *)

let () =
  let names =
    [ "y"; "old"; "gh"; nu; "rd.3"; "cl.1"; "tmp.0"; "r.x"; "old.x"; "gh.x"; "loop.0"; "a.b.c"; ""; "."; "x."; ".x";
      "rd."; "rd.007"; "rd.x"; "cl.1.x"; "cl.12.a"; "rd.1.x"; "tmp.0.x"; "old.7"; "gh.7"; "old.old"; "r.old"; "r.7";
      "7"; "007"; "loop.12"; "loop.x"; "ν.x"; "x.ν"; "old.x.y"; "a..b"; "cl.0.old"; "cl..x"; "f"; "twice" ]
  in
  List.iter
    (fun s ->
      let tag what = Printf.sprintf "the name %S: %s" s what in
      same T.name_kind (tag "classify") (n_kind (classify0 s)) (fun () -> N.classify s);
      List.iter
        (fun m ->
          let ms = match m with MUser -> "user" | MTrans -> "translation" in
          same T.bool (tag ("let_ok in " ^ ms ^ " mode")) (let_ok m s) (fun () -> N.let_ok (n_mode m) s);
          same T.bool (tag ("proc_ok in " ^ ms ^ " mode")) (proc_ok m s) (fun () -> N.proc_ok (n_mode m) s))
        [ MUser; MTrans ];
      same T.bool (tag "var_ok") (var_ok s) (fun () -> N.var_ok s);
      same T.bool (tag "copy_base") (copy_base s) (fun () -> N.copy_base s);
      same T.bool (tag "plain") (plain s) (fun () -> N.plain s);
      same T.(option (pair "before" str "after" str)) (tag "split_last") (split_last s) (fun () -> N.split_last s);
      same T.(option zint) (tag "decimal_of") (decimal_of s) (fun () -> N.decimal_of s);
      same T.str (tag "the copy r.s") (copy_name "r" s) (fun () -> N.copy_name "r" s);
      same T.str (tag "old.s") (old_name s) (fun () -> N.old_name s);
      same T.str (tag "gh.s") (gh_name s) (fun () -> N.gh_name s))
    names;
  List.iter
    (fun n ->
      let tag what = Printf.sprintf "the name %s.%d" what n in
      same T.str (tag "rd") (rd_name (z n)) (fun () -> N.rd_name n);
      same T.str (tag "cl") (cl_name (z n)) (fun () -> N.cl_name n);
      same T.str (tag "tmp") (tmp_name (z n)) (fun () -> N.tmp_name n);
      same T.str (tag "loop") (loop_name (z n)) (fun () -> N.loop_name n);
      same T.name_kind (tag "rd, classified") (n_kind (classify0 (rd_name (z n)))) (fun () -> N.classify (N.rd_name n)))
    [ 0; 1; 7; 10; 12; 99; 100; 12345 ]

(* ---- algorithm 2 on programs written by hand (Tests.v, stages 1–3) ---- *)

let one t e = [ fn "f" [] t e ]
let lread x y e = ERead (x, y, e)
let lwrite y a e = EWrite (y, a, e)
let lcall x f e = ECall (x, f, [], [], e)

(* The checker, in a mode, on Δ, contracts and procedures; the answer
   expected of Tests.v, accepted or not. *)
let typed name m delta sp p expected =
  let xr = ty_prog m delta sp p in
  same_result T.unit (name ^ ": ty_prog") xr
    (fun () -> N.ty_prog (n_mode m) (n_tenv delta) (n_hspec sp) (n_prog p))
    Fun.id;
  check (name ^ ": ty_prog as in Tests.v: " ^ x_err xr) (x_ok xr = expected)

let typed_client name m delta sp p cl expected =
  let xr = ty_client m delta sp p cl in
  same_result T.ty (name ^ ": ty_client") xr
    (fun () -> N.ty_client (n_mode m) (n_tenv delta) (n_hspec sp) (n_prog p) (n_client cl))
    n_ty;
  check (name ^ ": ty_client as in Tests.v: " ^ x_err xr) (x_ok xr = expected)

let () =
  typed "p and twice" MUser dA [] pp true;
  typed "a state variable as an atom" MUser dA [] (one TyArr (ERet (AVar "a"))) false;
  List.iteri
    (fun i (p, e) -> typed (Printf.sprintf "read and write %d" i) MUser dA [] p e)
    [ (one TyUnit (lread "t" "b" (ERet AUnit)), false);
      (one TyUnit (lwrite "b" (num 1) (ERet AUnit)), false);
      (one TyUnit (lwrite "a" (num 1) (ERet AUnit)), false);
      (one TyUnit (lwrite "x" (num 1) (ERet AUnit)), true);
      (one TyInt (lread "t" "a" (EPrim ("y", PGet, [ AVar "t"; num 0 ], lwrite "x" (AVar "y") (ERet (AVar "y"))))), true) ];
  List.iteri
    (fun i p -> typed (Printf.sprintf "fresh names %d" i) MUser dA [] p false)
    [ one TyUnit (lread "t" "a" (lread "t" "a" (ERet AUnit)));
      one TyInt (lread "x" "x" (ERet (AVar "x")));
      [ fn "f" [ ("x", TyInt) ] TyInt (ERet (AVar "x")) ];
      [ fn "f" [ ("y", TyInt) ] TyInt (lread "y" "x" (ERet (AVar "y"))) ] ];
  let bind_as x = one TyInt (lread x "x" (ERet (AVar x))) in
  List.iter
    (fun (x, user, trans) ->
      typed ("bound by let in user mode: " ^ x) MUser dA [] (bind_as x) user;
      typed ("bound by let in translation mode: " ^ x) MTrans dA [] (bind_as x) trans)
    [ ("y", true, true); ("old", false, false); ("gh", false, false); (nu, false, false); ("rd.3", false, true);
      ("cl.1", false, true); ("tmp.0", false, true); ("r.x", false, false); ("old.x", false, false);
      ("gh.x", false, false); ("loop.0", false, false); ("a.b.c", false, false) ];
  List.iteri
    (fun i (delta, e) -> typed (Printf.sprintf "state variables %d" i) MUser delta [] [] e)
    [ ([ ("b", TyBool) ], false); ([ ("a.b", TyInt) ], false); ([ ("a", TyInt); ("a", TyArr) ], false);
      ([ ("old", TyInt) ], false); ([ ("7", TyInt) ], false); ([ ("a", TyArr); ("x", TyInt) ], true) ];
  List.iter
    (fun (f, user, trans) ->
      typed ("a function named " ^ f ^ " in user mode") MUser dA [] [ fn f [] TyUnit (ERet AUnit) ] user;
      typed ("a function named " ^ f ^ " in translation mode") MTrans dA [] [ fn f [] TyUnit (ERet AUnit) ] trans)
    [ ("f", true, true); ("loop.0", false, true); ("cl.0", false, false); ("old", false, false) ];
  let hc_gh g = hc ~ghost:g [] ftrue [] in
  let caller f gs = fn f [] TyUnit (ECall ("cl.0", "loop.0", [], gs, ERet AUnit)) in
  let sp_gh = [ ("loop.0", hc_gh [ ("gh.a", TyArr) ]); ("loop.1", hc_gh [ ("gh.a", TyArr) ]) ] in
  List.iteri
    (fun i (d, e) -> typed (Printf.sprintf "ghost arguments %d" i) MTrans dA sp_gh [ loop0; d ] e)
    [ (caller "f" [ GOld "a" ], true); (caller "f" [], false); (caller "f" [ GOld "a"; GOld "a" ], false);
      (caller "f" [ GOld "x" ], false); (caller "f" [ GGh "a" ], false); (caller "loop.1" [ GGh "a" ], true);
      (caller "loop.1" [ GOld "a" ], true) ];
  typed_client "old.a outside a procedure" MTrans dA sp_gh [ loop0 ]
    { cl_pre = []; cl_body = ECall ("cl.0", "loop.0", [], [ GOld "a" ], ERet AUnit); cl_post = ftrue }
    false;
  List.iteri
    (fun i (g, e) -> typed (Printf.sprintf "ghost parameters %d" i) MTrans dA [ ("loop.0", hc_gh g) ] [ loop0 ] e)
    [ ([ ("gh.a", TyArr) ], true); ([ ("gh.a", TyInt) ], false); ([ ("gh.b", TyInt) ], false);
      ([ ("old.a", TyArr) ], false); ([ ("gh.a", TyArr); ("gh.a", TyArr) ], false) ];
  typed "ghost parameters in user mode" MUser dA [ ("p", hc_gh [ ("gh.a", TyArr) ]) ] pp false;
  let cl_twice post = { cl_pre = [ FLe (c 0, v "x") ]; cl_body = lcall "r" "twice" (ERet (AVar "r")); cl_post = post } in
  List.iteri
    (fun i (q, e) -> typed_client (Printf.sprintf "the scope of a client %d" i) MUser dA [] pp (cl_twice q) e)
    [ (FLe (c 0, v "x"), true); (FLe (c 0, TLen "a"), true); (FLe (c 0, v "y"), false); (FLe (c 0, v "a"), false) ];
  typed_client "exercise 1 by hand" MUser dXY [] [] { cl_pre = [ ex1_pre ]; cl_body = ex1; cl_post = ex1_post } true;
  List.iter
    (fun (x, e) ->
      typed ("the result of a call named " ^ x) MTrans dA [] [ pop_def; fn "f" [] TyUnit (ECall (x, "p", [], [], ERet AUnit)) ] e)
    [ ("r", true); ("cl.0", true); ("tmp.0", false); ("rd.0", false) ];
  typed "ghost_prog" MTrans dA sp_loop ghost_prog true;
  (* Other errors of the checker, each with its string. *)
  List.iter
    (fun (name, m, p, sp) -> typed name m dA sp p false)
    [ ("an unbound variable", MUser, one TyInt (ERet (AVar "z")), []);
      ("a boolean added", MUser, one TyInt (EPrim ("y", PAdd, [ num 1; ABool true ], ERet (AVar "y"))), []);
      ("an unknown function", MUser, one TyUnit (lcall "r" "g" (ERet AUnit)), []);
      ("a call without its argument", MUser, [ fn "g" [ ("k", TyInt) ] TyInt (ERet (AVar "k")); fn "f" [] TyInt (lcall "r" "g" (ERet (AVar "r"))) ], []);
      ("a condition over an array", MUser, one TyUnit (lread "t" "a" (EIf (CAtom (AVar "t"), ERet AUnit, ERet AUnit))), []);
      ("branches of different types", MUser, one TyInt (EIf (CCmp (CLt, num 0, num 1), ERet (num 0), ERet AUnit)), []);
      ("two parameters with one name", MUser, [ fn "f" [ ("k", TyInt); ("k", TyInt) ] TyInt (ERet (AVar "k")) ], []);
      ("a list parameter", MUser, [ fn "f" [ ("k", TyList) ] TyUnit (ERet AUnit) ], []);
      ("a list result", MUser, [ fn "f" [] TyList (ERet AUnit) ], []);
      ("a result of another type", MUser, one TyInt (ERet AUnit), []);
      ("a reserved parameter", MUser, [ fn "f" [ ("old", TyInt) ] TyUnit (ERet AUnit) ], []);
      ("a parameter with the name of a state variable", MUser, [ fn "f" [ ("x", TyInt) ] TyUnit (ERet AUnit) ], []);
      ("a state variable bound by let", MUser, one TyUnit (EPrim ("x", PAdd, [ num 1; num 1 ], ERet AUnit)), []);
      ("set of an integer", MUser, one TyUnit (lread "t" "x" (EPrim ("u", PSet, [ AVar "t"; num 0; num 0 ], ERet AUnit))), []);
      ("ghost arguments in user mode", MUser, [ pop_def; fn "f" [] TyUnit (ECall ("r", "p", [], [ GOld "a" ], ERet AUnit)) ], []);
      ("ghost parameters of another type", MTrans, [ loop0 ], [ ("loop.0", hc_gh [ ("gh.x", TyArr) ]) ]) ]

(* The scopes and sorts of the contracts; modifies (Tests.v). *)
let () =
  List.iteri
    (fun i (sp, e) ->
      let r = spec_ok dA sp pp in
      same T.bool (Printf.sprintf "spec_ok %d" i) r (fun () -> N.spec_ok (n_tenv dA) (n_hspec sp) (n_prog pp));
      check (Printf.sprintf "spec_ok %d as in Tests.v" i) (r = e))
    [ ([ ("p", c_pop) ], true);
      ([], true);
      ([ ("p", hc [ FLt (c 0, TLen "old.a") ] ftrue [ "a" ]) ], false);
      ([ ("p", hc [] (FEq (v "x", v "old.x")) [ "a" ]) ], true);
      ([ ("p", hc [] ftrue [ "b" ]) ], false);
      ([ ("q", c_true []) ], false);
      ([ ("p", c_pop); ("p", c_pop) ], false);
      ([ ("p", hc [ FLe (c 0, v "a") ] ftrue []) ], false);
      ([ ("twice", hc [] (FLe (c 0, v nu)) []) ], true);
      ([ ("p", hc [] (FLe (c 0, v "y")) []) ], false) ];
  same T.bool "spec_ok of ghost_prog" (spec_ok dA sp_loop ghost_prog) (fun () ->
      N.spec_ok (n_tenv dA) (n_hspec sp_loop) (n_prog ghost_prog));
  List.iteri
    (fun i (sp, e) ->
      let r = mods_ok sp pp in
      same T.bool (Printf.sprintf "mods_ok %d" i) r (fun () -> N.mods_ok (n_hspec sp) (n_prog pp));
      check (Printf.sprintf "mods_ok %d as in Tests.v" i) (r = e))
    [ ([ ("p", c_true [ "a" ]); ("twice", c_true [ "a" ]) ], true);
      ([ ("p", c_true []); ("twice", c_true [ "a" ]) ], false);
      ([ ("p", c_true [ "a" ]); ("twice", c_true []) ], false);
      ([ ("p", c_true [ "a" ]); ("twice", c_true [ "x" ]) ], false);
      ([ ("p", c_true [ "a" ]); ("twice", c_true [ "x"; "a" ]) ], true) ]

(* The generator and the index called directly (Tests.v, stage 2), and
   on every body and client of the examples below. *)
let () =
  let gen_same name p sp delta scope g phi e psi =
    same T.obligations (name ^ ": gen") (n_obligations (gen p sp delta scope g [] phi e psi)) (fun () ->
        N.gen (n_prog p) (n_hspec sp) (n_tenv delta) scope (n_tenv g) [] (n_formulas phi) (n_expr e) (n_formula psi));
    same T.wpf (name ^ ": windex") (n_wpf (windex p sp delta scope g [] e psi)) (fun () ->
        N.windex (n_prog p) (n_hspec sp) (n_tenv delta) scope (n_tenv g) [] (n_expr e) (n_formula psi));
    (* gen is flatten of the index, natively too. *)
    let tag = name ^ ": gen = flatten windex, natively" in
    Option.iter
      (fun (obs, flat) -> equal ~sides:("gen", "flatten windex") T.obligations tag obs flat)
      (natively tag (fun () ->
           let p', sp', d' = (n_prog p, n_hspec sp, n_tenv delta) in
           ( N.gen p' sp' d' scope (n_tenv g) [] (n_formulas phi) (n_expr e) (n_formula psi),
             N.flatten (n_formulas phi) (N.windex p' sp' d' scope (n_tenv g) [] (n_expr e) (n_formula psi)) )))
  in
  gen_same "exercise 1 by hand" [] [] dXY "client" [] [ ex1_pre ] ex1 ex1_post;
  gen_same "exercise 1 by hand under true" [] [] dXY "client" [] [] ex1 ex1_post;
  List.iter
    (fun (n, c') -> gen_same ("the body of p, " ^ n) pp [ ("p", c') ] dA "p" [] c'.hc_pre pop_def.fd_body c'.hc_post)
    [ ("c_pop", c_pop); ("c_true", c_true [ "a" ]) ];
  List.iter
    (fun (n, c') -> gen_same ("a client of p, " ^ n) pp [ ("p", c') ] dA "client" [] client_p.cl_pre client_p.cl_body client_p.cl_post)
    [ ("c_pop", c_pop); ("x in modifies", hc c_pop.hc_pre c_pop.hc_post [ "a"; "x" ]) ];
  List.iter
    (fun fd -> gen_same ("ghost goals, " ^ fd.fd_name) ghost_prog sp_loop dA fd.fd_name [] (hcontract_of sp_loop fd.fd_name).hc_pre fd.fd_body ftrue)
    [ ghost_caller "f" (GOld "a"); ghost_caller "loop.1" (GGh "a") ];
  List.iter
    (fun a ->
      List.iter
        (fun fd ->
          let c' = hcontract_of a.a_spec fd.fd_name in
          gen_same (a.a_name ^ ", the body of " ^ fd.fd_name) a.a_prog a.a_spec a.a_delta fd.fd_name fd.fd_params
            (pre_hyps c') fd.fd_body c'.hc_post)
        a.a_prog;
      Option.iter
        (fun cl -> gen_same (a.a_name ^ ", the client") a.a_prog a.a_spec a.a_delta "client" [] cl.cl_pre cl.cl_body cl.cl_post)
        a.a_client)
    anf_examples

(* check_prog and check_client on the programs written by hand, with
   prove and with the split; the kinds as in Tests.v where it states
   them. *)
let () =
  List.iter
    (fun a ->
      let m, delta, sp, p = (a.a_mode, a.a_delta, a.a_spec, a.a_prog) in
      let m', delta', sp', p' = (n_mode m, n_tenv delta, n_hspec sp, n_prog p) in
      same T.obligations (a.a_name ^ ": prog_obligations") (n_obligations (prog_obligations delta sp p)) (fun () ->
          N.prog_obligations delta' sp' p');
      same_result T.unit (a.a_name ^ ": prog_ok") (prog_ok m delta sp p) (fun () -> N.prog_ok m' delta' sp' p') Fun.id;
      both_oracles
        { each =
            (fun o ->
              compare_checked (a.a_name ^ ": check_prog " ^ o.o_name) o (check_prog o.xo m delta sp p) (fun () ->
                  N.check_prog o.no m' delta' sp' p')) };
      Option.iter
        (fun cl ->
          same T.obligations (a.a_name ^ ": client_obligations") (n_obligations (client_obligations delta sp p cl)) (fun () ->
              N.client_obligations delta' sp' p' (n_client cl));
          both_oracles
            { each =
                (fun o ->
                  compare_checked (a.a_name ^ ": check_client " ^ o.o_name) o (check_client o.xo m delta sp p cl) (fun () ->
                      N.check_client o.no m' delta' sp' p' (n_client cl))) })
        a.a_client)
    anf_examples;
  let expect name r e =
    check (name ^ ": as in Tests.v: " ^ show_kinds (kinds o_prove r)) (kinds o_prove r = Stdlib.Ok e)
  in
  let pr = Kind.Proved and rf = Kind.Refuted in
  expect "p and twice from 2 ≤ len a" (check_prog prove MUser dA (sp_pp 2) pp) [ pr; pr; pr; pr; pr ];
  expect "p and twice from 1 ≤ len a" (check_prog prove MUser dA (sp_pp 1) pp) [ pr; pr; pr; rf; pr ];
  expect "drain" (check_prog prove MUser dA sp_drain [ drain_def ]) [ pr; pr; pr ];
  expect "a client of drain" (check_client prove MUser dA sp_drain [ drain_def ] cl_drain) [ pr ];
  expect "loop.0 with gh.a" (check_prog prove MTrans dA (sp_ghost "gh.a") [ loop0_def; f_def ]) [ pr; pr; pr; pr; pr; pr ];
  (* Refused before any obligation, with the strings of Tests.v. *)
  List.iter
    (fun (name, m, sp, p, e) ->
      let xr = check_prog prove m dA sp p in
      compare_checked name o_prove xr (fun () -> N.check_prog N.prove (n_mode m) (n_tenv dA) (n_hspec sp) (n_prog p));
      check (name ^ ": refused with " ^ e ^ ": " ^ x_err xr) (x_err xr = e))
    [ ("twice outside its modifies", MUser, [ ("p", c_pop); ("twice", hc [] ftrue []) ], pp, "modifies");
      ("twice over y", MUser, [ ("p", c_pop); ("twice", hc [] (FEq (v "y", c 0)) [ "a" ]) ], pp, "the contracts: scope or sorts");
      ("loop.0 in user mode", MUser, sp_ghost "gh.a", [ loop0_def; f_def ], "function names");
      ("loop.0 with old.a in its contract", MTrans, sp_ghost "old.a", [ loop0_def; f_def ], "the contracts: scope or sorts") ]

(* ---- WHILE programs ---- *)

let n_rtables = List.map n_rtable

let compare_program (name, w0) =
  let w = number w0 in
  let w' = N.number (n_wprog w0) in
  same T.wprog (name ^ ": the numbered program") (n_wprog w) (fun () -> w');
  same T.rtable (name ^ ": main_Rs") (n_rtable (main_Rs w)) (fun () -> N.main_Rs w');
  same T.(list rtable) (name ^ ": proc_Rs") (n_rtables (List.map (proc_Rs w) w.w_procs)) (fun () -> List.map (N.proc_Rs w') w'.N.w_procs);
  same T.known (name ^ ": known") (let k, rs = known w.w_procs w.w_delta w.w_pre w.w_main in (n_formulas k, n_rtable rs))
    (fun () -> N.known w'.N.w_procs w'.N.w_delta w'.N.w_pre w'.N.w_main);
  same T.obligations (name ^ ": vc_obligations") (n_obligations (vc_obligations w)) (fun () -> N.vc_obligations w');
  same T.obligations (name ^ ": vc_obligations without R") (n_obligations (vc_obligations_with false w)) (fun () ->
      N.vc_obligations_with false w');
  same T.translation (name ^ ": translate") (n_translate (translate w)) (fun () -> N.translate w');
  same T.obligations (name ^ ": trans_obligations") (n_obligations (trans_obligations w)) (fun () -> N.trans_obligations w');
  same T.trace (name ^ ": trace_of") (n_trace (trace_of w0)) (fun () -> N.trace_of (n_wprog w0));
  same T.bool (name ^ ": vc_mods_ok") (vc_mods_ok w) (fun () -> N.vc_mods_ok w');
  same T.bool (name ^ ": conds_pure") (prog_all conds_pure w) (fun () -> N.prog_all N.conds_pure w');
  same_result T.unit (name ^ ": translation_ok") (translation_ok w) (fun () -> N.translation_ok w') Fun.id;
  same_result T.unit (name ^ ": source_ok") (source_ok w) (fun () -> N.source_ok w') Fun.id;
  same_result T.unit (name ^ ": program_ok") (program_ok w) (fun () -> N.program_ok w') Fun.id;
  (* The checks: with every oracle; check_triple and check_procs with
     prove. *)
  all_oracles
    { each =
        (fun o ->
          compare_checked (name ^ ": check_program " ^ o.o_name) o (check_program o.xo w0) (fun () ->
              N.check_program o.no (n_wprog w0))) };
  compare_verdicts (name ^ ": check_triple") o_prove (check_triple prove w0) (List.map (fun ob -> (ob, N.prove ob)) (N.triple_obligations w'));
  compare_verdicts (name ^ ": check_procs") o_prove (check_procs prove w0) (List.map (fun ob -> (ob, N.prove ob)) (N.procs_obligations w'));
  (* Algorithm 2 on the translation, in translation mode, both oracles. *)
  let (sp, p), cl = translate w in
  let sp', p', cl' = (n_hspec sp, n_prog p, n_client cl) in
  same T.bool (name ^ ": mods_ok of the translation") (mods_ok sp p) (fun () -> N.mods_ok sp' p');
  both_oracles
    { each =
        (fun o ->
          compare_checked (name ^ ": check_prog of the translation, " ^ o.o_name) o (check_prog o.xo MTrans w.w_delta sp p)
            (fun () -> N.check_prog o.no N.MTrans w'.N.w_delta sp' p');
          compare_checked (name ^ ": check_client of the translation, " ^ o.o_name) o
            (check_client o.xo MTrans w.w_delta sp p cl) (fun () -> N.check_client o.no N.MTrans w'.N.w_delta sp' p' cl')) }

let () =
  List.iter
    (fun (name, w0) ->
      compare_program (name, w0);
      check (name ^ ": accepted by program_ok: " ^ x_err (program_ok (number w0))) (x_ok (program_ok (number w0))))
    programs

(* The outcomes Tests.v states for the programs, by kind. *)
let () =
  let expect name o w0 e =
    let r = check_program o.xo w0 in
    check (name ^ ": " ^ o.o_name ^ " as in Tests.v: " ^ show_kinds (kinds o r)) (kinds o r = Stdlib.Ok e)
  in
  let pr = Kind.Proved and rf = Kind.Refuted and un = Kind.Unknown in
  expect "read" o_prove (read_prog read_pre read_post) [ pr; pr ];
  expect "read without 0 < len a" o_prove (read_prog [] read_post) [ rf; pr ];
  expect "call behind p_pop" o_prove (call_prog p_pop [ FEq (TLen "a", c 2) ] (FEq (TLen "a", c 1))) [ pr; pr; pr; pr ];
  expect "call behind p_true" o_prove call_true [ rf; pr ];
  expect "exercise 1" o_prove (ex1_prog [ ex1_pre ]) [ pr; pr ];
  expect "a[i] := 5; pop a" o_prove (set_prog set_pre) [ pr; pr; pr ];
  expect "a[i] := 5; pop a under true" o_prove (set_prog []) [ rf; rf; rf ];
  expect "sum" o_prove (sum_prog sum_pre) [ pr; pr; pr; pr ];
  expect "sum without n = len a" o_prove (sum_prog []) [ rf; pr; rf; pr ];
  expect "drain" o_prove drain_prog [ pr; pr; pr; pr; pr ];
  expect "nested loops in a procedure" o_prove nested_prog [ pr; pr; pr; pr; pr; pr ];
  expect "if i = n then skip else x := a[i]" o_prove (neq_prog neq_pre) [ un ];
  expect "if i = n then skip else x := a[i]" o_neq (neq_prog neq_pre) [ pr ];
  expect "if i = n …, without i ≤ n" o_neq (neq_prog (firstn 2 neq_pre)) [ rf ];
  expect "mult" o_prove mult_prog [ pr; pr; un ];
  expect "mult" o_lemma mult_prog [ pr; pr; Kind.Lemma "mult_valid" ];
  expect "mult" o_lemma_neq mult_prog [ pr; pr; Kind.Lemma "mult_valid" ];
  check "the native table: the obligations of mult, natively"
    (match natively "the obligations of mult" (fun () -> N.vc_obligations (N.number (n_wprog mult_prog))) with
     | Some obs -> List.map (fun e -> e.N.lm_ob) ntable = obs && List.for_all (fun e -> e.N.lm_name = "mult_valid") ntable
     | None -> false);
  same T.obligations "mult_obligations" (n_obligations mult_obligations) (fun () -> N.vc_obligations (N.number (n_wprog mult_prog)))

(* Known called directly (Tests.v): [false] recorded after an empty
   loop; nested loops. *)
let () =
  let kn name procs delta k c' =
    same T.known ("known: " ^ name) (let k', rs = known procs delta k c' in (n_formulas k', n_rtable rs)) (fun () ->
        N.known (List.map n_wproc procs) (n_tenv delta) (n_formulas k) (n_cmd c'))
  in
  kn "while i < i inv false" [] [ ("i", TyInt) ] [] (CWhile ("cl.0", "loop.0", WLt (WVar "i", WVar "i"), ffalse, CSkip));
  kn "nested loops" [] [ ("n", TyInt); ("i", TyInt); ("j", TyInt) ] [ FLe (c 0, v "n") ] (number nested_main).w_main;
  kn "if, both branches known" [] dXY [ FEq (v "y", c 1) ]
    (CIf (WLt (WVar "x", WNum (z 0)), CAssign ("x", WNum (z 0)), CAssign ("x", WNum (z 0))));
  kn "x := x + 1, x in its term" [] dXY [ FEq (v "x", c 1); FEq (v "y", v "x") ] (CAssign ("x", WAdd (WVar "x", WNum (z 1))))

(* ---- malformed WHILE programs ---- *)

(* Refused by check_program on both sides with one string, the one
   expected; the obligations, computed all the same, equal. *)
let () =
  let one_proc pr main = wprog dA [ pr ] [] main ftrue in
  let skip_proc name = proc name [] ftrue [] CSkip in
  List.iter
    (fun (name, w0, e) ->
      let xr = check_program prove w0 in
      compare_checked name o_prove xr (fun () -> N.check_program N.prove (n_wprog w0));
      check (name ^ ": refused with " ^ e ^ ": " ^ x_err xr) (x_err xr = e);
      let w = number w0 in
      let w' = N.number (n_wprog w0) in
      same T.obligations (name ^ ": vc_obligations") (n_obligations (vc_obligations w)) (fun () -> N.vc_obligations w');
      same T.translation (name ^ ": translate") (n_translate (translate w)) (fun () -> N.translate w');
      same T.obligations (name ^ ": trans_obligations") (n_obligations (trans_obligations w)) (fun () -> N.trans_obligations w'))
    [ ("a read in a condition", wprog dAI [] [] (CIf (WLt (get "a" (WNum (z 0)), WNum (z 1)), CSkip, CSkip)) ftrue,
       "a read in a condition");
      ("a read in the condition of a loop", wprog dAI [] [] (while_ (WLt (WVar "i", get "a" (WNum (z 0)))) ftrue CSkip) ftrue,
       "a read in a condition");
      ("x := z, z undeclared", wprog [ ("x", TyInt) ] [] [] (CAssign ("x", WVar "z")) ftrue, "not a state variable: z");
      ("pop a in a procedure without modifies", wprog call_delta [ proc "p" [] ftrue [] (CPop "a") ] [] (CCall ("", "p")) ftrue,
       "modifies");
      ("a loop in a procedure beyond its modifies",
       one_proc (proc "p" [] ftrue [] (while_ (WLt (WVar "x", WNum (z 3))) ftrue (CAssign ("x", WAdd (WVar "x", WNum (z 1)))))) CSkip,
       "modifies");
      ("a loop of the main command with old.a",
       wprog dAI [] [] (while_ (WLt (WNum (z 0), WLen "a")) (FLe (TLen "a", TLen (old_name "a"))) (CPop "a")) ftrue,
       "an invariant: scope or sorts");
      ("an invariant of a procedure with gh.x",
       wprog [ ("x", TyInt) ] [ proc "p" [] ftrue [] (while_ (WLt (WNum (z 0), WNum (z 0))) (FEq (v "x", v (gh_name "x"))) CSkip) ] []
         (CCall ("", "p")) ftrue,
       "an invariant: scope or sorts");
      ("an invariant of a procedure gh.x = gh.x",
       wprog [ ("x", TyInt) ] [ proc "p" [] ftrue [] (while_ (WLt (WNum (z 0), WNum (z 0))) (FEq (v (gh_name "x"), v (gh_name "x"))) CSkip) ] []
         (CCall ("", "p")) ftrue,
       "an invariant: scope or sorts");
      ("an undeclared variable before a loop", wprog dS [] sum_pre (CSeq (CAssign ("i", WVar "z"), sum_cmd_with ftrue)) sum_post,
       "not a state variable: z");
      ("a boolean state variable", wprog [ ("b", TyBool) ] [] [] CSkip ftrue, "state variables");
      ("a state variable with a dot", wprog [ ("a.b", TyInt) ] [] [] CSkip ftrue, "state variables");
      ("a state variable of digits", wprog [ ("7", TyInt) ] [] [] CSkip ftrue, "state variables");
      ("a state variable old", wprog [ ("old", TyInt) ] [] [] CSkip ftrue, "state variables");
      ("two state variables with one name", wprog [ ("a", TyInt); ("a", TyArr) ] [] [] CSkip ftrue, "state variables");
      ("two procedures with one name", wprog dA [ skip_proc "p"; skip_proc "p" ] [] CSkip ftrue, "function names");
      ("a procedure named old", one_proc (skip_proc "old") CSkip, "function names");
      ("a procedure named cl.0", one_proc (skip_proc "cl.0") CSkip, "function names");
      ("a procedure named loop.0 beside a loop",
       wprog dAI [ skip_proc "loop.0" ] [] (while_ (WLt (WVar "i", WNum (z 3))) ftrue (CAssign ("i", WAdd (WVar "i", WNum (z 1))))) ftrue,
       "function names");
      ("a call of an unknown procedure", wprog dA [] [] (CCall ("", "q")) ftrue, "unknown function q");
      ("a call of the procedure of a loop, the table empty",
       wprog [] [] [] (CSeq (while_ (WLt (WNum (z 0), WNum (z 0))) ftrue CSkip, CCall ("", "loop.0"))) ftrue,
       "unknown function loop.0");
      ("a procedure named loop.5, no loop", one_proc (skip_proc "loop.5") CSkip, "function names");
      ("a precondition over an undeclared name", wprog dA [] [ FLe (c 0, v "z") ] CSkip ftrue, "scope of the client");
      ("old.x in the main postcondition", wprog dA [] [] CSkip (FEq (v "x", v "old.x")), "scope of the client");
      ("a procedure postcondition over an undeclared name", one_proc (proc "p" [] (FEq (v "z", c 0)) [] CSkip) CSkip,
       "the contracts: scope or sorts");
      ("modifies of an undeclared name", one_proc (proc "p" [] ftrue [ "z" ] CSkip) CSkip, "the contracts: scope or sorts");
      ("an invariant over an undeclared name",
       wprog dAI [] [] (while_ (WLt (WVar "i", WNum (z 3))) (FLe (c 0, v "z")) (CAssign ("i", WAdd (WVar "i", WNum (z 1))))) ftrue,
       "an invariant: scope or sorts");
      ("an assignment to an undeclared name", wprog dA [] [] (CAssign ("q", WNum (z 1))) ftrue, "not a state variable: q");
      ("an integer assigned to an array", wprog dA [] [] (CAssign ("a", WNum (z 1))) ftrue, "value written to a");
      ("an integer variable assigned to an array", wprog dA [] [] (CAssign ("a", WVar "x")) ftrue, "value written to a");
      ("len of an integer", wprog dA [] [] (CAssign ("x", WLen "x")) ftrue, "arguments of length");
      ("a read of an integer", wprog dA [] [] (CAssign ("x", get "x" (WNum (z 0)))) ftrue, "arguments of get");
      ("pop of an integer", wprog dA [] [] (CPop "x") ftrue, "arguments of pop");
      ("a write into an integer", wprog dA [] [] (CSet ("x", WNum (z 0), WNum (z 1))) ftrue, "arguments of set");
      ("an array added", wprog dA [] [] (CAssign ("x", WAdd (WVar "a", WNum (z 1)))) ftrue, "arguments of +");
      ("an array subtracted", wprog dA [] [] (CAssign ("x", WSub (WNum (z 1), WVar "a"))) ftrue, "arguments of -");
      ("an array compared", wprog dA [] [] (CIf (WLt (WVar "a", WNum (z 0)), CSkip, CSkip)) ftrue, "condition") ]

(* ---- the oracles over an oracle on obligations of their own ---- *)

let () =
  let ob hs g = { ob_label = LResult "t"; ob_hyps = hs; ob_goal = g } in
  let neq_ab = ob [ FNot (FEq (v "a", v "b")); FEq (v "a", v "b") ] ffalse in
  let neq_two = ob [ FAnd (FNot (FEq (v "a", v "b")), FNot (FEq (v "c", c 0))) ] (FLe (v "a", v "a")) in
  let mult_short =
    { ob_label = LResult "loop.0"; ob_hyps = [ FLe (c 0, v "m"); FLe (c 0, v "x") ]; ob_goal = FLe (c 0, TAdd (v "x", v "m")) }
  in
  let neq_refuted = ob [ FNot (FEq (v "a", v "b")); FLe (v "a", v "b") ] (FLt (v "b", v "a")) in
  let neq_three = ob [ FNot (FEq (v "a", c 0)); FNot (FEq (v "b", c 0)); FNot (FEq (v "a", v "b")) ] (FLe (c 0, c 1)) in
  let obs =
    [ ("a ≠ b, a = b ⊢ false", neq_ab); ("two disequalities", neq_two); ("the short form of mult", mult_short);
      ("a ≠ b, a ≤ b ⊢ b < a", neq_refuted); ("three disequalities", neq_three) ]
    @ List.mapi (fun i o -> (Printf.sprintf "the obligation %d of mult" i, o)) mult_obligations
  in
  List.iter
    (fun (name, o) ->
      let o' = n_obligation o in
      same T.obligations (name ^ ": neq_parts") (n_obligations (neq_parts o)) (fun () -> N.neq_parts o');
      same T.(option lemma) (name ^ ": lookup") (Option.map n_lemma (lookup mult_table o)) (fun () -> N.lookup ntable o');
      all_oracles
        { each =
            (fun orc ->
              Option.iter
                (fun vn -> compare_verdicts (name ^ ": " ^ orc.o_name) orc [ (o, orc.xo o) ] [ (o', vn) ])
                (natively name (fun () -> orc.no o'))) })
    obs;
  let expect name orc o e = check (name ^ ": " ^ orc.o_name ^ " as in Tests.v") (orc.xk (orc.xo o) = e) in
  expect "a ≠ b, a = b ⊢ false" o_prove neq_ab Kind.Unknown;
  expect "a ≠ b, a = b ⊢ false" o_neq neq_ab Kind.Proved;
  check "a ≠ b, a = b ⊢ false: two certificates" (match neq_oracle prove neq_ab with Proved cs -> List.length cs = 2 | _ -> false);
  check "two disequalities: four parts" (List.length (neq_parts neq_two) = 4);
  expect "the short form of mult" o_lemma mult_short Kind.Unknown;
  check "the short form of mult: in no entry" (lookup mult_table mult_short = None);
  check "the table: three entries" (List.map (fun e -> e.lm_name) mult_table = [ "mult_valid"; "mult_valid"; "mult_valid" ])

(* ---- the heap ---- *)

(* The states of the counter-models of either side, the same on both
   sides; their admissibility, the precondition there, the runs from
   them, of the command as written and numbered. *)
let compare_states name h (ms : cmodel list) =
  List.iteri
    (fun i m ->
      let tag = Printf.sprintf "%s: the state of counter-model %d" name i in
      let h' = n_htriple h in
      let s = state_of_cmodel h m in
      same T.hstate tag (n_hstate s) (fun () -> N.state_of_cmodel h' (n_cmodel m));
      same T.bool (tag ^ ": hadm") (hadm h s) (fun () -> N.hadm h' (n_hstate s));
      List.iteri
        (fun j p ->
          same T.bool (Printf.sprintf "%s: precondition %d there" tag j) (pevalb no_kappa (hval s) p) (fun () ->
              N.hsat (n_hstate s) (n_formula p)))
        (h.h_pre @ [ h.h_post ]);
      same T.hanswer (tag ^ ": the run") (n_hanswer (hrun h.h_cmd s)) (fun () -> N.hrun h'.N.h_cmd (n_hstate s));
      same T.hanswer (tag ^ ": the run of the numbered command") (n_hanswer (hrun (hnumber h).h_cmd s)) (fun () ->
          N.hrun (N.hnumber h').N.h_cmd (n_hstate s)))
    ms

let models_x = function Ok l -> List.filter_map (fun (_, vx) -> match vx with Refuted m -> Some m | _ -> None) l | Err _ -> []

let models_n = function
  | Stdlib.Ok l -> List.filter_map (fun (_, vn) -> match vn with N.Refuted m -> Some (x_cmodel m) | _ -> None) l
  | Stdlib.Error _ -> []

let () =
  List.iter
    (fun (name, h) ->
      let hn = hnumber h in
      let h' = n_htriple h in
      same T.htriple (name ^ ": hnumber") (n_htriple hn) (fun () -> N.hnumber h');
      same_result T.unit (name ^ ": ty_heap") (ty_heap hn) (fun () -> N.ty_heap (N.hnumber h')) Fun.id;
      check (name ^ ": typed: " ^ x_err (ty_heap hn)) (x_ok (ty_heap hn));
      let k = hwp client_scope hn.h_cmd (WGoal (LResult client_scope, hn.h_post)) in
      let k' () = N.hwp N.client_scope (N.hnumber h').N.h_cmd (N.WGoal (N.LResult N.client_scope, n_formula hn.h_post)) in
      same T.wpf (name ^ ": hwp") (n_wpf k) k';
      List.iter
        (fun b -> same T.strs (name ^ ": aliases of " ^ b) (aliases b k) (fun () -> N.aliases b (k' ())))
        h.h_addrs;
      same T.obligations (name ^ ": heap_obligations") (n_obligations (heap_obligations hn)) (fun () -> N.heap_obligations (N.hnumber h'));
      both_oracles
        { each =
            (fun o ->
              let xr = check_heap o.xo h in
              compare_checked (name ^ ": check_heap " ^ o.o_name) o xr (fun () -> N.check_heap o.no h');
              compare_states (name ^ ", " ^ o.o_name ^ ", the extract's models") h (models_x xr);
              Option.iter
                (fun nr -> compare_states (name ^ ", " ^ o.o_name ^ ", the native models") h (models_n nr))
                (natively name (fun () -> N.check_heap o.no h'))) })
    heap_triples;
  (* The outcomes of Tests.v. *)
  let expect name o h e =
    let r = check_heap o.xo h in
    check (name ^ ": " ^ o.o_name ^ " as in Tests.v: " ^ show_kinds (kinds o r)) (kinds o r = Stdlib.Ok e)
  in
  let pr = Kind.Proved and rf = Kind.Refuted and un = Kind.Unknown in
  expect "pop_safe" o_prove pop_safe [ pr; pr; un; pr ];
  expect "pop_safe" o_neq pop_safe [ pr; pr; pr; pr ];
  expect "pop_alias" o_neq pop_alias [ pr; pr; rf; pr ];
  expect "pop from if a = b" o_prove pop_guarded [ pr; pr; un; pr ];
  expect "pop from if a = b" o_neq pop_guarded [ pr; pr; pr; pr ];
  check "nine branches: 19 obligations" (List.length (heap_obligations (hnumber nine_branches)) = 19);
  (match check_heap (neq_oracle prove) pop_alias with
   | Ok [ _; _; (_, Refuted m); _ ] ->
       let s = state_of_cmodel pop_alias m in
       check "pop_alias: the state of the counter-model is admissible" (hadm pop_alias s);
       check "pop_alias: its run is stuck on the bounds" (hrun pop_alias.h_cmd s = HStuck (SBounds ([], z 0, z 0)))
   | _ -> check "pop_alias: refuted on the case a = b" false);
  (* The runs of Tests.v. *)
  let hst vs hp = { hs_vars = List.map (fun (x, k) -> (x, z k)) vs; hs_heap = List.map (fun (p, l) -> (z p, List.map z l)) hp } in
  List.iteri
    (fun i (cmd, s, e) ->
      let r = hrun cmd s in
      same T.hanswer (Printf.sprintf "run %d" i) (n_hanswer r) (fun () -> N.hrun (n_cmd cmd) (n_hstate s));
      check (Printf.sprintf "run %d as in Tests.v" i) (r = e))
    [ (pop_cmd, hst [ ("n", 0); ("x", 0); ("a", 1); ("b", 2) ] [ (1, [ 5; 6; 7 ]); (2, [ 8 ]) ],
       HDone (hst [ ("n", 3); ("x", 7); ("a", 1); ("b", 2) ] [ (1, [ 5; 6; 7 ]); (2, []) ]));
      (pop_cmd, hst [ ("n", 0); ("x", 0); ("a", 1); ("b", 1) ] [ (1, [ 5; 6; 7 ]) ], HStuck (SBounds ([ z 5; z 6 ], z 2, z 2)));
      (CSeq (CSet ("a", WNum (z 0), WNum (z 9)), CAssign ("x", get "b" (WNum (z 0)))),
       hst [ ("x", 0); ("a", 0); ("b", 0) ] [ (0, [ 1; 2 ]) ], HDone (hst [ ("x", 9); ("a", 0); ("b", 0) ] [ (0, [ 9; 2 ]) ]));
      (CPop "a", hst [ ("a", 0) ] [ (0, []) ], HStuck SEmpty);
      (CAssign ("x", WVar "y"), hst [ ("x", 0) ] [], HStuck (SAbsent "y"));
      (CPop "a", hst [ ("a", 3) ] [ (0, [ 1 ]) ], HStuck (SAbsent "a"));
      (CWhile ("", "", WLt (WNum (z 0), WNum (z 1)), ftrue, CSkip), hst [] [], HStuck (SType "a loop in the heap variant"));
      (CCall ("", "p"), hst [] [], HStuck (SType "a call in the heap variant"));
      (CSet ("a", WNum (z 2), WNum (z 9)), hst [ ("a", 0) ] [ (0, [ 1; 2 ]) ], HStuck (SBounds ([ z 1; z 2 ], z 2, z 2)));
      (CIf (WLe (WVar "a", WNum (z 0)), CPop "a", CSkip), hst [ ("a", 0) ] [ (0, [ 1; 2 ]) ],
       HDone (hst [ ("a", 0) ] [ (0, [ 1 ]) ])) ];
  (* The refusals of Tests.v, with their strings. *)
  let htriple_of cmd = htriple [ "n"; "x" ] [ "a"; "b" ] [] cmd ftrue in
  List.iteri
    (fun i (h, e) ->
      let name = Printf.sprintf "heap refusal %d (%s)" i e in
      let xr = ty_heap (hnumber h) in
      same_result T.unit (name ^ ": ty_heap") xr (fun () -> N.ty_heap (N.hnumber (n_htriple h))) Fun.id;
      check (name ^ ": as in Tests.v: " ^ x_err xr) (x_err xr = e);
      compare_checked (name ^ ": check_heap") o_prove (check_heap prove h) (fun () -> N.check_heap N.prove (n_htriple h)))
    [ (htriple_of (while_ (WLt (WVar "n", WNum (z 0))) ftrue CSkip), "a loop in the heap variant");
      (htriple_of (CCall ("", "p")), "a call in the heap variant: p");
      (htriple_of (CAssign ("a", WNum (z 0))), "an address name is immutable: a");
      (htriple_of (CAssign ("z", WNum (z 0))), "not a variable: z");
      (htriple_of (CAssign ("x", WLen "n")), "not an address name: n");
      (htriple_of (CPop "n"), "not an address name: n");
      (htriple_of (CAssign ("x", WVar "y")), "not a variable: y");
      (htriple_of (CIf (WEq (get "a" (WNum (z 0)), WNum (z 0)), CSkip, CSkip)), "a read in a condition");
      (htriple [ "a" ] [ "a" ] [] CSkip ftrue, "variables and address names");
      (htriple [ "old" ] [ "a" ] [] CSkip ftrue, "variables and address names");
      (htriple [ "n" ] [ "a" ] [ FLt (c 0, TLen "n") ] CSkip ftrue, "the pre- and postcondition: scope or sorts");
      (htriple [ "n" ] [ "a" ] [] CSkip (FEq (v "z", c 0)), "the pre- and postcondition: scope or sorts");
      (htriple [ "n" ] [ "a" ] [ FAtom (BVar "n") ] CSkip ftrue, "the pre- and postcondition: scope or sorts");
      (htriple [ "n" ] [ "a" ] [] (CSet ("a", get "n" (WNum (z 0)), WNum (z 0))) ftrue, "not an address name: n");
      (htriple [ "n" ] [ "a" ] [] (CIf (WLt (WVar "n", WNum (z 0)), CSkip, CPop "n")) ftrue, "not an address name: n") ];
  List.iter
    (fun (name, h) ->
      same_result T.unit (name ^ ": ty_heap") (ty_heap (hnumber h)) (fun () -> N.ty_heap (N.hnumber (n_htriple h))) Fun.id;
      check (name ^ ": typed as in Tests.v") (x_ok (ty_heap (hnumber h))))
    [ ("an address name as an integer",
       htriple_of (CSeq (CSet ("a", WNum (z 0), WVar "b"), CIf (WEq (WVar "a", WVar "b"), CSkip, CPop "b"))));
      ("demonstration 2", pop_safe) ]

(* Every listed divergence occurs: a fix of either solver that removes
   one removes it from the list. *)
let () =
  List.iter
    (fun ((name, i, kx, kn) as d) ->
      check
        (Printf.sprintf "%s: obligation %d: the divergence %s / %s occurs" name i (Kind.to_string kx) (Kind.to_string kn))
        (List.mem d !diverged))
    divergences

let () = summary "native reference"
