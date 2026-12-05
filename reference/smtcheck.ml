(* The comparison with SMT solvers (optional): z3 and cvc5, through
   smt.ml of lecture 9 (the translation of an obligation into SMT-LIB,
   the runs, the reader of the answers), compiled from the submodule.

   Every obligation of the examples of bridge.ml — algorithm 1 with and
   without R on the WHILE programs, algorithm 2 on their translations,
   the programs and clients with a state checked by algorithm 2
   directly, the heap triples — is written in SMT-LIB into _build/smt
   and decided by every solver named in SOLVERS (by default z3 and cvc5)
   that is installed, and by both difference solvers of lecture 9, the
   one of the extract (prove) and the native one (Hoare_native.prove):
   - Proved, on either side, must be unsat for every solver;
   - Refuted, on either side, must be sat;
   - the model of every sat answer, read back, must falsify the
     obligation both for the extract (check_counter) and for the
     native reference (falsifies): a check of the translation;
   - an obligation both sides leave Unknown is listed with the answers
     of the solvers, which must agree; one where the two sides differ
     (diff.ml lists the known ones) is listed with them as well.
   A solver that is not installed is skipped; at least one is needed.

   The names the script cannot hold as they are, the reader and the runs
   are tested by lecture 9 (its smtcheck.ml and smttest.ml), where
   smt.ml lives: the obligations here are those of lecture 9's logic.

   Then each solver as an oracle for the obligations the difference
   solver of the extract does not decide, on demonstration 3: its unsat
   is trusted, not a checked certificate, and the theorems of the
   artifact do not cover a run with trusted answers. *)
(* Zarith's Z, before the extract's own module Z hides it. *)
module Big = Z

open Hoare
module N = Hoare_native
module L = Liquid_native
open Bridge

let failures = ref 0
let checks = ref 0

let check name b =
  incr checks;
  if not b then begin incr failures; Printf.printf "FAIL %s\n" name end

let kind = function Proved _ -> "Proved" | Refuted _ -> "Refuted" | Unknown _ -> "Unknown"
let nkind = function N.Proved _ -> "Proved" | N.Refuted _ -> "Refuted" | N.Unknown _ -> "Unknown"
let answer = function Smt.Unsat -> "unsat" | Smt.Sat _ -> "sat" | Smt.Unknown why -> "unknown (" ^ why ^ ")"
let short = function Smt.Unsat -> "unsat" | Smt.Sat _ -> "sat" | Smt.Unknown _ -> "unknown"

(* ---- the solvers ---- *)

let requested =
  match Sys.getenv_opt "SOLVERS" with
  | Some s -> List.filter (fun x -> x <> "") (String.split_on_char ' ' s)
  | None -> List.map (fun (sv : Smt.solver) -> sv.name) Smt.solvers

let solvers =
  List.filter_map
    (fun name ->
      match List.find_opt (fun (sv : Smt.solver) -> sv.name = name) Smt.solvers with
      | None -> Printf.printf "%s: not a solver of smt.ml, skipped\n" name; None
      | Some sv when not (Smt.installed sv) -> Printf.printf "%s: not installed (%s), skipped\n" name sv.exe; None
      | Some sv -> Some sv)
    requested

let () =
  if solvers = [] then begin print_endline "no SMT solver installed: the comparison is optional"; exit 1 end

(* ---- the obligations ---- *)

let tagged n obs = List.map (fun ob -> (n, ob)) obs

(* The obligations of a check that is not refused before them. *)
let checked = function Ok l -> List.map fst l | Err _ -> []

let of_program (name, w0) =
  let w = number w0 in
  tagged (name ^ ", algorithm 1") (vc_obligations w)
  @ tagged (name ^ ", algorithm 1 without R") (vc_obligations_with false w)
  @ tagged (name ^ ", the translation") (trans_obligations w)

let of_anf a =
  tagged a.a_name (checked (check_prog prove a.a_mode a.a_delta a.a_spec a.a_prog))
  @
  match a.a_client with
  | Some cl -> tagged (a.a_name ^ ", the client") (checked (check_client prove a.a_mode a.a_delta a.a_spec a.a_prog cl))
  | None -> []

let all =
  List.concat_map of_program programs
  @ List.concat_map of_anf anf_examples
  @ List.concat_map (fun (n, h) -> tagged ("the heap triple " ^ n) (checked (check_heap prove h))) heap_triples

(* The first occurrence of every obligation. *)
let distinct l =
  let rec go seen = function
    | [] -> []
    | (n, ob) :: rest -> if List.mem ob seen then go seen rest else (n, ob) :: go (ob :: seen) rest
  in
  go [] l

(* ---- the comparison ---- *)

let dir = "smt"
let () = if not (Sys.file_exists dir) then Sys.mkdir dir 0o755

(* One obligation: both difference solvers and every solver, the script
   kept in [file]. *)
let compare_one file tag ob =
  let ob' = n_obligation ob in
  let kx = kind (prove ob) and kn = nkind (N.prove ob') in
  let answers = List.map (fun (sv : Smt.solver) -> (sv, Smt.check sv ~file ob')) solvers in
  List.iter
    (fun ((sv : Smt.solver), a) ->
      let tag = tag ^ ", " ^ sv.name in
      List.iter
        (fun (side, k) ->
          match (k, a) with
          | "Proved", Smt.Unsat | "Refuted", Smt.Sat _ | "Unknown", _ -> ()
          | _ -> check (tag ^ ": " ^ k ^ " for " ^ side ^ ", " ^ answer a) false)
        [ ("the extract", kx); ("the native solver", kn) ];
      match a with
      | Smt.Sat m ->
          check (tag ^ ": its model falsifies it for the native reference") (N.falsifies m ob');
          check (tag ^ ": its model falsifies it for the extract") (check_counter (x_cmodel m) ob)
      | Smt.Unsat | Smt.Unknown _ -> ())
    answers;
  (if kx = "Unknown" || kn = "Unknown" then
     match answers with
     | (_, a0) :: rest ->
         List.iter
           (fun ((sv : Smt.solver), a) ->
             check (tag ^ ": " ^ sv.name ^ " agrees, " ^ answer a ^ " and " ^ answer a0) (short a = short a0))
           rest
     | [] -> ());
  (kx, kn, answers)

let () =
  let obs = distinct all in
  let proved = ref 0 and refuted = ref 0 and undecided = ref [] in
  List.iteri
    (fun i (n, ob) ->
      let file = Filename.concat dir (Printf.sprintf "%03d.smt2" (i + 1)) in
      let ob' = n_obligation ob in
      let tag = Printf.sprintf "%s: %s [%s]" n (Smt.label ob'.L.ob_label) file in
      match compare_one file tag ob with
      | "Proved", "Proved", _ -> incr proved
      | "Refuted", "Refuted", _ -> incr refuted
      | kx, kn, answers -> undecided := (tag, ob', kx, kn, answers) :: !undecided)
    obs;
  let names = String.concat " and " (List.map (fun (sv : Smt.solver) -> sv.name) solvers) in
  Printf.printf "%s on %d obligations of the examples, the scripts in _build/smt:\n" names (List.length obs);
  Printf.printf "  Proved by both difference solvers: %d, all unsat\n" !proved;
  Printf.printf "  Refuted by both: %d, all sat, the models falsify them on both sides\n" !refuted;
  Printf.printf "  Unknown to either: %d (extract / native)\n" (List.length !undecided);
  List.iter
    (fun (tag, ob', kx, kn, answers) ->
      Printf.printf "    %s: %s / %s\n      %s\n" tag kx kn (Smt.show ob'.L.ob_goal);
      List.iter (fun ((sv : Smt.solver), a) -> Printf.printf "      %s: %s\n" sv.name (answer a)) answers)
    (List.rev !undecided)

(* ---- a solver as a trusted oracle ---- *)

type proof = Checked of cert | Trusted

let oracle_of (sv : Smt.solver) ob : proof verdict =
  match prove ob with
  | Proved c -> Proved (Checked c)
  | Refuted m -> Refuted m
  | Unknown why -> (
      match Smt.check sv (n_obligation ob) with
      | Smt.Unsat -> Proved Trusted
      | Smt.Sat m ->
          let m = x_cmodel m in
          if check_counter m ob then Refuted m else Unknown why
      | Smt.Unknown _ -> Unknown why)

let trusted l = List.length (List.filter (function _, Proved Trusted -> true | _ -> false) l)

(* Demonstration 3: algorithm 1 leaves the preservation 0 ≤ x + m
   Unknown, and algorithm 2 on the translation the same goal over
   tmp.4; a solver decides both. *)
let () =
  print_endline "a solver as an oracle for what the difference solver leaves Unknown; unsat is trusted:";
  let w = number mult_prog in
  let (sp, p), _ = translate w in
  check "demonstration 3: not accepted by the difference solver" (not (accepted (check_program prove mult_prog)));
  List.iter
    (fun (sv : Smt.solver) ->
      let oracle = oracle_of sv in
      List.iter
        (fun (what, r) ->
          match r with
          | Ok l ->
              Printf.printf "  %s: %s %s, %d answer(s) trusted\n" sv.name what
                (if all_proved l then "accepted" else "not accepted") (trusted l);
              check (sv.name ^ ": " ^ what ^ " accepted, one answer trusted") (all_proved l && trusted l = 1)
          | Err why -> check (sv.name ^ ": " ^ what ^ ": " ^ why) false)
        [ ("demonstration 3 by algorithm 1", check_program oracle mult_prog);
          ("demonstration 3 by algorithm 2 on the translation", check_prog oracle MTrans w.w_delta sp p) ])
    solvers;
  Printf.printf "%s: %d checks, %d failures\n" (String.concat ", " (List.map (fun (sv : Smt.solver) -> sv.name) solvers))
    !checks !failures;
  if !failures > 0 then exit 1
