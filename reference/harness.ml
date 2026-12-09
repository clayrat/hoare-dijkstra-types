(* The frame of the checks of diff.ml and smtcheck.ml: the counts, a
   check, a call of the native reference that may raise, the kinds of
   verdicts, and the comparison of a value of the extract, translated,
   with the native one.  A comparison that fails prints where the two
   values first differ and both values there, by the printers of native
   values below: formulas and labels as smt.ml of lecture 9 shows them,
   the rest in the notation of extraction/pretty.ml on one line, a
   sequence nested to the left in parentheses.  Where the two values
   print alike, the notation hides the difference: both are shown as
   constructors, under the form they share. *)

module N = Bridge.N

(* ---- the checks ---- *)

let failures = ref 0
let checks = ref 0

(* A check; [why], computed only on a failure, explains it in lines. *)
let check ?(why = fun () -> []) name b =
  incr checks;
  if not b then begin
    incr failures;
    Printf.printf "FAIL %s\n" name;
    List.iter (Printf.printf "  %s\n") (why ())
  end

(* A call of the native reference: an exception is a failure of the
   check [name], not the end of the run. *)
let natively name f =
  try Some (f ()) with e -> check (name ^ ": the native reference raises " ^ Printexc.to_string e) false; None

let check_natively name f = Option.iter (check name) (natively name f)

(* The counts, and the exit status 1 after a failure. *)
let summary what =
  Printf.printf "%s: %d checks, %d failures\n" what !checks !failures;
  if !failures > 0 then exit 1

(* ---- the kinds of verdicts ---- *)

(* A verdict without its evidence; [Lemma] a proof by a lemma of a
   table, under its name. *)
module Kind = struct
  type t = Proved | Lemma of string | Refuted | Unknown

  let to_string = function Proved -> "Proved" | Lemma name -> "lemma " ^ name | Refuted -> "Refuted" | Unknown -> "Unknown"
end

let kind_x = function Hoare.Proved _ -> Kind.Proved | Hoare.Refuted _ -> Kind.Refuted | Hoare.Unknown _ -> Kind.Unknown
let kind_n = function N.Proved _ -> Kind.Proved | N.Refuted _ -> Kind.Refuted | N.Unknown _ -> Kind.Unknown

(* ---- native values: where two of them differ ---- *)

module T = struct
  (* The first place where two values differ: the path to it from the
     top, and the value of each side there.  Where both values print
     alike, [same] is that form and the sides are shown as constructors. *)
  type place = { path : string list; same : string option; xs : string; ns : string }

  (* A type: its printer, its printer by constructors, which tells every
     two values apart, and the search for that place, called on two
     values that differ. *)
  type 'a t = { show : 'a -> string; ctors : 'a -> string; diff : 'a -> 'a -> place }

  (* Two values that differ, here: as printed, or as constructors if
     they print alike. *)
  let here show ctors x n =
    let xs = show x and ns = show n in
    if xs <> ns then { path = []; same = None; xs; ns } else { path = []; same = Some xs; xs = ctors x; ns = ctors n }

  let under step p = { p with path = step :: p.path }

  (* A type searched as a whole; [ctors] may be left out where [show]
     tells every two values apart. *)
  let leaf ?ctors show =
    let ctors = Option.value ctors ~default:show in
    { show; ctors; diff = here show ctors }

  (* The lines that explain a failure of [x = n], the two sides under
     their names. *)
  let explain ?(sides = ("the extract", "natively")) t x n =
    let p = t.diff x n in
    let a, b = sides in
    let side s v = s ^ ":" ^ String.make (max (String.length a) (String.length b) - String.length s + 1) ' ' ^ v in
    (match p.path with [] -> [] | path -> [ "at " ^ String.concat " › " path ])
    @ (match p.same with None -> [] | Some s -> [ "both print as " ^ s ^ "; as constructors:" ])
    @ [ side a p.xs; side b p.ns ]

  (* ---- constructors ---- *)

  (* A string literal: quotes, backslashes and control characters
     escaped, the rest as it is, ν included. *)
  let quote s =
    let b = Buffer.create (String.length s + 2) in
    Buffer.add_char b '"';
    String.iter
      (fun c ->
        match c with
        | '"' | '\\' -> Buffer.add_char b '\\'; Buffer.add_char b c
        | c when Char.code c < 32 || Char.code c = 127 -> Buffer.add_string b (Printf.sprintf "\\x%02x" (Char.code c))
        | c -> Buffer.add_char b c)
      s;
    Buffer.add_char b '"';
    Buffer.contents b

  (* A constructor applied to its arguments, as OCaml writes it: a single
     argument without parentheses when it is a literal, a list, a record,
     a tuple or a constant constructor. *)
  let app c = function
    | [] -> c
    | [ a ] when a <> "" && (String.contains "\"[{(" a.[0] || not (String.contains a ' ' || a.[0] = '-')) -> c ^ " " ^ a
    | args -> c ^ " (" ^ String.concat ", " args ^ ")"

  let ctors_list f l = "[" ^ String.concat "; " (List.map f l) ^ "]"

  (* ---- record, list, option ---- *)

  (* A field of a record or a component of a tuple: its name, its
     projection and its type. *)
  type 'r field = F : string * ('r -> 'a) * 'a t -> 'r field

  (* The first field that differs; the whole values if none does, the
     fields listed not being all of them. *)
  let record ?show ?ctors fs =
    let fields by_ctors r =
      "{ "
      ^ String.concat "; "
          (List.map (fun (F (name, get, t)) -> name ^ " = " ^ (if by_ctors then t.ctors else t.show) (get r)) fs)
      ^ " }"
    in
    let show = Option.value show ~default:(fields false) and ctors = Option.value ctors ~default:(fields true) in
    let differs x n (F (name, get, t)) = if get x = get n then None else Some (under name (t.diff (get x) (get n))) in
    { show; ctors; diff = (fun x n -> match List.find_map (differs x n) fs with Some p -> p | None -> here show ctors x n) }

  let pair a ta b tb =
    record
      ~show:(fun (x, y) -> "(" ^ ta.show x ^ ", " ^ tb.show y ^ ")")
      ~ctors:(fun (x, y) -> "(" ^ ta.ctors x ^ ", " ^ tb.ctors y ^ ")")
      [ F (a, fst, ta); F (b, snd, tb) ]

  (* The first position where two lists differ, from 0; where one ends,
     what is left of the other. *)
  let list t =
    let left pr = function
      | [] -> "the end"
      | [ x ] -> pr x
      | x :: l -> Printf.sprintf "%s and %d more" (pr x) (List.length l)
    in
    let rec diff i xs ns =
      match xs, ns with
      | x :: xs', n :: ns' -> if x = n then diff (i + 1) xs' ns' else under ("#" ^ string_of_int i) (t.diff x n)
      | _ -> under ("#" ^ string_of_int i) (here (left t.show) (left t.ctors) xs ns)
    in
    { show = (fun l -> "[" ^ String.concat "; " (List.map t.show l) ^ "]"); ctors = ctors_list t.ctors; diff = diff 0 }

  let option t =
    let show = function None -> "None" | Some x -> "Some " ^ t.show x in
    let ctors = function None -> "None" | Some x -> app "Some" [ t.ctors x ] in
    { show; ctors; diff = (fun x n -> match x, n with Some a, Some b -> under "Some" (t.diff a b) | _ -> here show ctors x n) }

  let unit = leaf (fun () -> "()")
  let bool = leaf string_of_bool
  let str = leaf quote
  let zint = leaf Z.to_string
  let strs = list str

  (* ---- names ---- *)

  let name_kind =
    let z = Z.to_string in
    leaf (function
      | N.KPlain -> "KPlain"
      | N.KRd n -> app "KRd" [ z n ]
      | N.KCl n -> app "KCl" [ z n ]
      | N.KTmp n -> app "KTmp" [ z n ]
      | N.KLoop n -> app "KLoop" [ z n ]
      | N.KCopy (r, y) -> app "KCopy" [ quote r; quote y ]
      | N.KOld y -> app "KOld" [ quote y ]
      | N.KGh y -> app "KGh" [ quote y ]
      | N.KOther -> "KOther")

  (* ---- the logic ---- *)

  let rec ctors_term = function
    | N.TVar x -> app "TVar" [ quote x ]
    | N.TConst z -> app "TConst" [ Z.to_string z ]
    | N.TAdd (a, b) -> app "TAdd" [ ctors_term a; ctors_term b ]
    | N.TSub (a, b) -> app "TSub" [ ctors_term a; ctors_term b ]
    | N.TMul (k, t) -> app "TMul" [ Z.to_string k; ctors_term t ]
    | N.TLen a -> app "TLen" [ quote a ]

  let ctors_batom = function N.BVar x -> app "BVar" [ quote x ] | N.BConst c -> app "BConst" [ string_of_bool c ]
  let ctors_arg = function N.UInt t -> app "UInt" [ ctors_term t ] | N.UBool b -> app "UBool" [ ctors_batom b ]

  let rec ctors_formula = function
    | N.FLe (a, b) -> app "FLe" [ ctors_term a; ctors_term b ]
    | N.FLt (a, b) -> app "FLt" [ ctors_term a; ctors_term b ]
    | N.FEq (a, b) -> app "FEq" [ ctors_term a; ctors_term b ]
    | N.FAtom b -> app "FAtom" [ ctors_batom b ]
    | N.FKappa (k, us) -> app "FKappa" [ quote k; ctors_list ctors_arg us ]
    | N.FAnd (p, q) -> app "FAnd" [ ctors_formula p; ctors_formula q ]
    | N.FOr (p, q) -> app "FOr" [ ctors_formula p; ctors_formula q ]
    | N.FNot p -> app "FNot" [ ctors_formula p ]

  let ctors_label = function
    | N.LResult s -> app "LResult" [ quote s ]
    | N.LPre (s, f, x) -> app "LPre" [ quote s; quote f; quote x ]
    | N.LMeasureNonneg f -> app "LMeasureNonneg" [ quote f ]
    | N.LMeasureDecr (f, x) -> app "LMeasureDecr" [ quote f; quote x ]

  let formula = leaf ~ctors:ctors_formula Smt.show
  let formulas = list formula
  let label = leaf ~ctors:ctors_label Smt.label

  let obligation =
    record
      ~show:(fun ob ->
        Smt.label ob.N.ob_label ^ ": " ^ String.concat ", " (List.map Smt.show ob.N.ob_hyps) ^ " ⊢ " ^ Smt.show ob.N.ob_goal)
      [ F ("ob_label", (fun ob -> ob.N.ob_label), label);
        F ("ob_hyps", (fun ob -> ob.N.ob_hyps), formulas);
        F ("ob_goal", (fun ob -> ob.N.ob_goal), formula) ]

  let obligations = list obligation

  let rec show_wpf = function
    | N.WGoal (l, g) -> "[" ^ Smt.label l ^ "] " ^ Smt.show g
    | N.WAnd (a, b) -> "(" ^ show_wpf a ^ " ∧ " ^ show_wpf b ^ ")"
    | N.WImp (h, w) -> "(" ^ Smt.show h ^ " ⇒ " ^ show_wpf w ^ ")"
    | N.WAll (x, w) -> "(∀" ^ x ^ ". " ^ show_wpf w ^ ")"

  let rec ctors_wpf = function
    | N.WGoal (l, g) -> app "WGoal" [ ctors_label l; ctors_formula g ]
    | N.WAnd (a, b) -> app "WAnd" [ ctors_wpf a; ctors_wpf b ]
    | N.WImp (h, w) -> app "WImp" [ ctors_formula h; ctors_wpf w ]
    | N.WAll (x, w) -> app "WAll" [ quote x; ctors_wpf w ]

  (* Down the nodes both sides share. *)
  let rec diff_wpf w n =
    match w, n with
    | N.WAnd (a, b), N.WAnd (a', b') -> if a <> a' then under "∧ left" (diff_wpf a a') else under "∧ right" (diff_wpf b b')
    | N.WImp (h, w'), N.WImp (h', n') when h = h' -> under (Smt.show h ^ " ⇒") (diff_wpf w' n')
    | N.WAll (x, w'), N.WAll (x', n') when x = x' -> under ("∀" ^ x) (diff_wpf w' n')
    | _ -> here show_wpf ctors_wpf w n

  let wpf = { show = show_wpf; ctors = ctors_wpf; diff = diff_wpf }

  (* ---- types and WHILE programs ---- *)

  let ty = leaf (function N.TyInt -> "Int" | N.TyBool -> "Bool" | N.TyUnit -> "Unit" | N.TyArr -> "Array Int" | N.TyList -> "List Int")
  let senv = list (pair "name" str "type" ty)
  let slot s = if s = "" then "" else "{" ^ s ^ "}"

  let rec show_wterm = function
    | N.WVar x -> x
    | N.WNum z -> Z.to_string z
    | N.WAdd (a, b) -> "(" ^ show_wterm a ^ " + " ^ show_wterm b ^ ")"
    | N.WSub (a, b) -> "(" ^ show_wterm a ^ " - " ^ show_wterm b ^ ")"
    | N.WLen a -> "len " ^ a
    | N.WGet (r, a, i) -> a ^ "[" ^ show_wterm i ^ "]" ^ slot r

  let show_wcond = function
    | N.WLt (a, b) -> show_wterm a ^ " < " ^ show_wterm b
    | N.WLe (a, b) -> show_wterm a ^ " ≤ " ^ show_wterm b
    | N.WEq (a, b) -> show_wterm a ^ " = " ^ show_wterm b

  (* A sequence is read to the right, as examples.ml and Tests.v nest
     it: one nested to the left is put in parentheses. *)
  let rec show_cmd = function
    | N.CSkip -> "skip"
    | N.CAssign (x, t) -> x ^ " := " ^ show_wterm t
    | N.CSet (a, i, t) -> a ^ "[" ^ show_wterm i ^ "] := " ^ show_wterm t
    | N.CPop a -> "pop " ^ a
    | N.CSeq ((N.CSeq _ as c1), c2) -> "(" ^ show_cmd c1 ^ "); " ^ show_cmd c2
    | N.CSeq (c1, c2) -> show_cmd c1 ^ "; " ^ show_cmd c2
    | N.CIf (b, c1, c2) -> "if " ^ show_wcond b ^ " then " ^ show_cmd c1 ^ " else " ^ show_cmd c2 ^ " end"
    | N.CWhile (r, lp, b, inv, c) ->
        "while" ^ (if r = "" && lp = "" then "" else "{" ^ lp ^ ", " ^ r ^ "}") ^ " " ^ show_wcond b ^ " inv " ^ Smt.show inv
        ^ " do " ^ show_cmd c ^ " done"
    | N.CCall (r, p) -> "call" ^ slot r ^ " " ^ p

  let rec ctors_wterm = function
    | N.WVar x -> app "WVar" [ quote x ]
    | N.WNum z -> app "WNum" [ Z.to_string z ]
    | N.WAdd (a, b) -> app "WAdd" [ ctors_wterm a; ctors_wterm b ]
    | N.WSub (a, b) -> app "WSub" [ ctors_wterm a; ctors_wterm b ]
    | N.WLen a -> app "WLen" [ quote a ]
    | N.WGet (r, a, i) -> app "WGet" [ quote r; quote a; ctors_wterm i ]

  let ctors_wcond = function
    | N.WLt (a, b) -> app "WLt" [ ctors_wterm a; ctors_wterm b ]
    | N.WLe (a, b) -> app "WLe" [ ctors_wterm a; ctors_wterm b ]
    | N.WEq (a, b) -> app "WEq" [ ctors_wterm a; ctors_wterm b ]

  let rec ctors_cmd = function
    | N.CSkip -> "CSkip"
    | N.CAssign (x, t) -> app "CAssign" [ quote x; ctors_wterm t ]
    | N.CSet (a, i, t) -> app "CSet" [ quote a; ctors_wterm i; ctors_wterm t ]
    | N.CPop a -> app "CPop" [ quote a ]
    | N.CSeq (c1, c2) -> app "CSeq" [ ctors_cmd c1; ctors_cmd c2 ]
    | N.CIf (b, c1, c2) -> app "CIf" [ ctors_wcond b; ctors_cmd c1; ctors_cmd c2 ]
    | N.CWhile (r, lp, b, inv, c) -> app "CWhile" [ quote r; quote lp; ctors_wcond b; ctors_formula inv; ctors_cmd c ]
    | N.CCall (r, p) -> app "CCall" [ quote r; quote p ]

  let cmd = leaf ~ctors:ctors_cmd show_cmd

  let wproc =
    record
      [ F ("pr_name", (fun pr -> pr.N.pr_name), str);
        F ("pr_pre", (fun pr -> pr.N.pr_pre), formulas);
        F ("pr_post", (fun pr -> pr.N.pr_post), formula);
        F ("pr_mod", (fun pr -> pr.N.pr_mod), strs);
        F ("pr_body", (fun pr -> pr.N.pr_body), cmd) ]

  let wprog =
    record
      [ F ("w_delta", (fun w -> w.N.w_delta), senv);
        F ("w_procs", (fun w -> w.N.w_procs), list wproc);
        F ("w_pre", (fun w -> w.N.w_pre), formulas);
        F ("w_main", (fun w -> w.N.w_main), cmd);
        F ("w_post", (fun w -> w.N.w_post), formula) ]

  (* The tables of Known, and its facts with its table. *)
  let rtable = list (pair "loop" str "R" formulas)
  let known = pair "facts" formulas "table" rtable

  (* ---- programs with a state ---- *)

  let show_atom = function N.AVar x -> x | N.ANum z -> Z.to_string z | N.ABool b -> string_of_bool b | N.AUnit -> "()"
  let show_app f args = f ^ "(" ^ String.concat ", " (List.map show_atom args) ^ ")"

  let show_cond = function
    | N.CAtom a -> show_atom a
    | N.CCmp (c, a, b) -> show_atom a ^ (match c with N.CLt -> " < " | N.CLe -> " ≤ " | N.CEq -> " = ") ^ show_atom b

  let show_garg = function N.GOld y -> N.old_name y | N.GGh y -> N.gh_name y

  let rec show_expr = function
    | N.ERet a -> show_atom a
    | N.EPrim (x, p, args, e) -> "let " ^ x ^ " = " ^ show_app (N.prim_name p) args ^ " in " ^ show_expr e
    | N.ECall (x, f, args, gs, e) ->
        "let " ^ x ^ " = " ^ show_app f args
        ^ (if gs = [] then "" else " {" ^ String.concat ", " (List.map show_garg gs) ^ "}")
        ^ " in " ^ show_expr e
    | N.ERead (x, y, e) -> "let " ^ x ^ " = read " ^ y ^ " in " ^ show_expr e
    | N.EWrite (y, a, e) -> "write " ^ y ^ " " ^ show_atom a ^ "; " ^ show_expr e
    | N.EIf (c, e1, e2) -> "(if " ^ show_cond c ^ " then " ^ show_expr e1 ^ " else " ^ show_expr e2 ^ ")"

  let ctors_atom = function
    | N.AVar x -> app "AVar" [ quote x ]
    | N.ANum z -> app "ANum" [ Z.to_string z ]
    | N.ABool b -> app "ABool" [ string_of_bool b ]
    | N.AUnit -> "AUnit"

  let ctors_cond = function
    | N.CAtom a -> app "CAtom" [ ctors_atom a ]
    | N.CCmp (c, a, b) ->
        app "CCmp" [ (match c with N.CLt -> "CLt" | N.CLe -> "CLe" | N.CEq -> "CEq"); ctors_atom a; ctors_atom b ]

  let ctors_prim = function
    | N.PAdd -> "PAdd"
    | N.PSub -> "PSub"
    | N.PLength -> "PLength"
    | N.PGet -> "PGet"
    | N.PSet -> "PSet"
    | N.PPop -> "PPop"

  let ctors_garg = function N.GOld y -> app "GOld" [ quote y ] | N.GGh y -> app "GGh" [ quote y ]

  let rec ctors_expr = function
    | N.ERet a -> app "ERet" [ ctors_atom a ]
    | N.EPrim (x, p, args, e) -> app "EPrim" [ quote x; ctors_prim p; ctors_list ctors_atom args; ctors_expr e ]
    | N.ECall (x, f, args, gs, e) ->
        app "ECall" [ quote x; quote f; ctors_list ctors_atom args; ctors_list ctors_garg gs; ctors_expr e ]
    | N.ERead (x, y, e) -> app "ERead" [ quote x; quote y; ctors_expr e ]
    | N.EWrite (y, a, e) -> app "EWrite" [ quote y; ctors_atom a; ctors_expr e ]
    | N.EIf (c, e1, e2) -> app "EIf" [ ctors_cond c; ctors_expr e1; ctors_expr e2 ]

  let expr = leaf ~ctors:ctors_expr show_expr

  let hcontract =
    record
      [ F ("hc_ghost", (fun c -> c.N.hc_ghost), senv);
        F ("hc_pre", (fun c -> c.N.hc_pre), formulas);
        F ("hc_post", (fun c -> c.N.hc_post), formula);
        F ("hc_mod", (fun c -> c.N.hc_mod), strs) ]

  let hspec = list (pair "name" str "contract" hcontract)

  let fundef =
    record
      [ F ("fd_name", (fun fd -> fd.N.fd_name), str);
        F ("fd_params", (fun fd -> fd.N.fd_params), senv);
        F ("fd_ret", (fun fd -> fd.N.fd_ret), ty);
        F ("fd_body", (fun fd -> fd.N.fd_body), expr) ]

  let prog = list fundef

  let client =
    record
      [ F ("cl_pre", (fun cl -> cl.N.cl_pre), formulas);
        F ("cl_body", (fun cl -> cl.N.cl_body), expr);
        F ("cl_post", (fun cl -> cl.N.cl_post), formula) ]

  (* The contracts, the procedures and the client of a translation. *)
  let translation =
    record
      [ F ("contracts", (fun (sp, _, _) -> sp), hspec);
        F ("procedures", (fun (_, p, _) -> p), prog);
        F ("client", (fun (_, _, cl) -> cl), client) ]

  let trace =
    record
      [ F ("trace_prog", (fun t -> t.N.trace_prog), wprog);
        F ("trace_spec", (fun t -> t.N.trace_spec), hspec);
        F ("trace_procs", (fun t -> t.N.trace_procs), prog);
        F ("trace_client", (fun t -> t.N.trace_client), client);
        F ("trace_wp", (fun t -> t.N.trace_wp), wpf);
        F ("trace_index", (fun t -> t.N.trace_index), wpf);
        F ("trace_vcs", (fun t -> t.N.trace_vcs), obligations);
        F ("trace_obs", (fun t -> t.N.trace_obs), obligations) ]

  let lemma = record [ F ("lm_name", (fun e -> e.N.lm_name), str); F ("lm_ob", (fun e -> e.N.lm_ob), obligation) ]

  (* ---- the heap ---- *)

  let htriple =
    record
      [ F ("h_vars", (fun h -> h.N.h_vars), strs);
        F ("h_addrs", (fun h -> h.N.h_addrs), strs);
        F ("h_pre", (fun h -> h.N.h_pre), formulas);
        F ("h_cmd", (fun h -> h.N.h_cmd), cmd);
        F ("h_post", (fun h -> h.N.h_post), formula) ]

  let hstate =
    record
      [ F ("hs_vars", (fun s -> s.N.hs_vars), list (pair "name" str "value" zint));
        F ("hs_heap", (fun s -> s.N.hs_heap), list (pair "address" zint "array" (list zint))) ]

  let show_stuck = function
    | N.SBounds (l, i, n) ->
        "index " ^ Z.to_string i ^ " out of the bounds of " ^ (list zint).show l ^ " (length " ^ Z.to_string n ^ ")"
    | N.SEmpty -> "pop of an empty array"
    | N.SAbsent x -> "absent: " ^ x
    | N.SType what -> what

  let ctors_stuck = function
    | N.SBounds (l, i, n) -> app "SBounds" [ (list zint).ctors l; Z.to_string i; Z.to_string n ]
    | N.SEmpty -> "SEmpty"
    | N.SAbsent x -> app "SAbsent" [ quote x ]
    | N.SType what -> app "SType" [ quote what ]

  let hanswer =
    let show = function N.HDone s -> "Done: " ^ hstate.show s | N.HStuck why -> "Stuck: " ^ show_stuck why in
    let ctors = function N.HDone s -> app "HDone" [ hstate.ctors s ] | N.HStuck why -> app "HStuck" [ ctors_stuck why ] in
    { show;
      ctors;
      diff = (fun x n -> match x, n with N.HDone s, N.HDone s' -> under "Done" (hstate.diff s s') | _ -> here show ctors x n) }
end

(* ---- comparisons ---- *)

(* [x] equals [n], or the place where they first differ is printed;
   [sides] names them, by default the extract and the native reference. *)
let equal ?sides (t : 'a T.t) name (x : 'a) (n : 'a) = check ~why:(fun () -> T.explain ?sides t x n) name (x = n)

(* [x], translated, equals the native [nf ()]. *)
let same t name x nf = Option.iter (equal t name x) (natively name nf)

(* Results: both accept, the answer of the extract translated by [conv]
   equal to the native one, or both refuse with one error string. *)
let same_result t name (xr : (string, 'a) Hoare.result) nf (conv : 'a -> 'b) =
  Option.iter
    (fun (nr : ('b, string) result) ->
      match xr, nr with
      | Hoare.Ok a, Ok b -> equal t (name ^ ": accepted by both, the same answer") (conv a) b
      | Hoare.Err e, Error e' -> check (name ^ ": refused by both: " ^ e ^ " / " ^ e') (e = e')
      | Hoare.Ok _, Error e -> check (name ^ ": refused natively only: " ^ e) false
      | Hoare.Err e, Ok _ -> check (name ^ ": refused by the extract only: " ^ e) false)
    (natively name nf)
