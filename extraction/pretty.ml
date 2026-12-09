(* Printers for the extract: WHILE programs with their procedures and
   loops, the translation into ANF with a state and its Hoare contracts,
   formulas, nested wp formulas and indices, flat obligations, verdicts
   with their certificates (cycles of edges, lists of them after the split
   of disequalities, names of lemmas) and counter-models, the trace of
   weakening, the states and answers of both evaluators.  The printers of
   the logic, the certificates and weakening are those of lecture 9.
   Integers are Zarith's exact integers throughout. *)
open Hoare

let zs = Big_int_Z.string_of_big_int
let zi = Big_int_Z.big_int_of_int
let is_zero z = Big_int_Z.sign_big_int z = 0
let is_neg z = Big_int_Z.sign_big_int z < 0
let zneg = Big_int_Z.minus_big_int

(* ---- the logic (lecture 9) ---- *)

let node = function NZero -> "0" | NInt x -> x | NBool b -> b | NLen a -> "len " ^ a

(* Terms by precedence: 0 sums, 1 products, 2 atoms. *)
let rec term_p prec t =
  let par p s = if prec > p then "(" ^ s ^ ")" else s in
  match t with
  | TVar x -> x
  | TConst z -> if is_neg z then "(" ^ zs z ^ ")" else zs z
  | TLen a -> "len " ^ a
  | TAdd (t1, t2) -> par 0 (term_p 0 t1 ^ " + " ^ term_p 1 t2)
  | TSub (t1, t2) -> par 0 (term_p 0 t1 ^ " - " ^ term_p 1 t2)
  | TMul (k, t) -> par 1 (zs k ^ "·" ^ term_p 2 t)

let term = term_p 0

let batom = function BVar b -> b | BConst c -> string_of_bool c
let arg = function UInt t -> term t | UBool b -> batom b

(* Formulas by precedence: 0 ∨, 1 ∧, 2 ¬ and atoms; a comparison or a
   connective under ¬ in parentheses, ¬(a = b). *)
let rec formula_p prec p =
  let par q s = if prec > q then "(" ^ s ^ ")" else s in
  match p with
  | FLe (t1, t2) -> term t1 ^ " ≤ " ^ term t2
  | FLt (t1, t2) -> term t1 ^ " < " ^ term t2
  | FEq (t1, t2) -> term t1 ^ " = " ^ term t2
  | FAtom b -> batom b
  | FKappa (k, us) -> k ^ "(" ^ String.concat ", " (List.map arg us) ^ ")"
  | FAnd (p, q) -> par 1 (formula_p 1 p ^ " ∧ " ^ formula_p 1 q)
  | FOr (p, q) -> par 0 (formula_p 0 p ^ " ∨ " ^ formula_p 0 q)
  | FNot (FAtom _ as p) | FNot (FKappa _ as p) | FNot (FNot _ as p) -> "¬" ^ formula_p 3 p
  | FNot p -> "¬(" ^ formula_p 0 p ^ ")"

let formula = formula_p 0

(* A list of formulas as one conjunction; the empty one is true. *)
let formulas = function [] -> "true" | ps -> String.concat ", " (List.map formula ps)

let label = function
  | LResult s -> "result of " ^ s
  | LPre (s, callee, x) -> "pre of " ^ callee ^ (if x = "" then "" else " at " ^ x) ^ " in " ^ s
  | LMeasureNonneg s -> "measure of " ^ s ^ " non-negative"
  | LMeasureDecr (s, x) -> "measure of " ^ s ^ " decreases at " ^ x

let obligation (ob : obligation) =
  let hyps = match ob.ob_hyps with [] -> "" | hs -> String.concat ", " (List.map formula hs) ^ " " in
  hyps ^ "⊢ " ^ formula ob.ob_goal

(* ---- certificates and counter-models (lecture 9) ---- *)

let edge ((a, w), b) =
  let lhs =
    match a with
    | NZero -> zs w
    | _ -> if is_zero w then node a else if is_neg w then node a ^ " - " ^ zs (zneg w) else node a ^ " + " ^ zs w
  in
  lhs ^ " ≤ " ^ node b

let cycle c = "[" ^ String.concat "; " (List.map edge c) ^ "]"

(* The cycle of an entailment printed from the negation of the goal, when
   it goes through it; only the printing turns it. *)
let from_negation e c =
  let n = negate e in
  let rec go before = function
    | [] -> c
    | f :: rest -> if f = n then (f :: rest) @ List.rev before else go (f :: before) rest
  in
  go [] c

let cert_item = function
  | CertTrivial -> "true"
  | CertCycle (None, c) -> "hypotheses contradictory: " ^ cycle c
  | CertCycle (Some e, c) -> edge e ^ " by the cycle " ^ cycle (from_negation e c)

let elim_step ((n, s) : elim) = "eliminate " ^ node n ^ " := " ^ term s

let cert_lines (c : cert) = List.map elim_step c.cert_elim @ List.map cert_item c.cert_items

let cmodel (m : cmodel) =
  let ints = List.map (fun (x, z) -> x ^ " = " ^ zs z) m.cm_int in
  let bools = List.map (fun (b, c) -> b ^ " = " ^ string_of_bool c) m.cm_bool in
  let lens = List.map (fun (a, z) -> "len " ^ a ^ " = " ^ zs z) m.cm_len in
  match ints @ bools @ lens with [] -> "any valuation" | l -> String.concat ", " l

let verdict_short = function
  | Proved _ -> "Proved"
  | Refuted m -> "Refuted: " ^ cmodel m
  | Unknown why -> "Unknown: " ^ why

(* A verdict with its certificate printed by [lines], one per line. *)
let verdict_with lines ind v =
  match v with
  | Proved c -> "Proved" ^ String.concat "" (List.map (fun s -> "\n" ^ String.make ind ' ' ^ s) (lines c))
  | v -> verdict_short v

(* The difference solver. *)
let verdict ind (v : cert verdict) = verdict_with cert_lines ind v

(* After the split of disequalities: a certificate per part. *)
let neq_verdict ind (v : cert list verdict) =
  verdict_with
    (fun cs ->
      List.concat
        (List.mapi (fun i c -> Printf.sprintf "part %d:" (i + 1) :: List.map (fun s -> "  " ^ s) (cert_lines c)) cs))
    ind v

(* With a table of lemmas: the solver's certificate or the name of a lemma. *)
let lemma_verdict lines ind v =
  match v with
  | Proved (Inr name) -> "Proved by the lemma " ^ name
  | Proved (Inl c) -> verdict_with lines ind (Proved c)
  | Refuted m -> verdict_short (Refuted m)
  | Unknown why -> verdict_short (Unknown why)

(* ---- nested formulas: wp and the index ---- *)

let rec wpf ind w =
  let pad = String.make ind ' ' in
  match w with
  | WGoal (_, g) -> pad ^ formula g
  | WAnd (w1, w2) -> wpf ind w1 ^ "\n" ^ pad ^ "∧\n" ^ wpf ind w2
  | WImp (h, w) -> pad ^ formula h ^ " ⇒\n" ^ wpf (ind + 2) w
  | WAll (x, w) -> pad ^ "∀" ^ x ^ ".\n" ^ wpf (ind + 2) w

(* ---- weakening (lecture 9) ---- *)

let qualifiers qs = match qs with [] -> "true" | _ -> String.concat ", " (List.map formula qs)

let wevent = function
  | WRound n -> "round " ^ zs n
  | WStep (l, k, removed, kept) ->
      let why =
        match removed with
        | [] -> "nothing removed"
        | _ ->
            String.concat "; "
              (List.map (fun ((q, _), m) -> "removed " ^ formula q ^ " (counter-model " ^ cmodel m ^ ")") removed)
      in
      "  " ^ label l ^ " ⊢ " ^ k ^ ": " ^ qualifiers kept ^ "\n    " ^ why

let solution (s : solution) = String.concat "; " (List.map (fun (k, qs) -> k ^ " := " ^ qualifiers qs) s)

(* ---- WHILE ---- *)

let ty = function TyInt -> "Int" | TyBool -> "Bool" | TyUnit -> "Unit" | TyArr -> "Array Int" | TyList -> "List Int"

let decls (g : (string * ty) list) = String.concat ", " (List.map (fun (x, t) -> x ^ " : " ^ ty t) g)

(* A filled name slot, after the numbering pass. *)
let slot s = if s = "" then "" else "{" ^ s ^ "}"

let rec wterm_p prec t =
  let par p s = if prec > p then "(" ^ s ^ ")" else s in
  match t with
  | WVar x -> x
  | WNum z -> if is_neg z then "(" ^ zs z ^ ")" else zs z
  | WAdd (t1, t2) -> par 0 (wterm_p 0 t1 ^ " + " ^ wterm_p 1 t2)
  | WSub (t1, t2) -> par 0 (wterm_p 0 t1 ^ " - " ^ wterm_p 1 t2)
  | WLen a -> "len " ^ a
  | WGet (r, a, i) -> a ^ "[" ^ wterm_p 0 i ^ "]" ^ slot r

let wterm = wterm_p 0

let wcond = function
  | WLt (t1, t2) -> wterm t1 ^ " < " ^ wterm t2
  | WLe (t1, t2) -> wterm t1 ^ " ≤ " ^ wterm t2
  | WEq (t1, t2) -> wterm t1 ^ " = " ^ wterm t2

(* A command, one statement per line, the blocks indented. *)
let rec cmd ind c =
  let pad = String.make ind ' ' in
  match c with
  | CSkip -> pad ^ "skip"
  | CAssign (x, t) -> pad ^ x ^ " := " ^ wterm t
  | CSet (a, i, t) -> pad ^ a ^ "[" ^ wterm i ^ "] := " ^ wterm t
  | CPop a -> pad ^ "pop " ^ a
  | CSeq (c1, c2) -> cmd ind c1 ^ ";\n" ^ cmd ind c2
  | CIf (b, c1, c2) ->
      pad ^ "if " ^ wcond b ^ " then\n" ^ cmd (ind + 2) c1 ^ "\n" ^ pad ^ "else\n" ^ cmd (ind + 2) c2 ^ "\n" ^ pad
      ^ "end"
  | CWhile (r, lp, b, inv, body) ->
      let names = if lp = "" && r = "" then "" else "{" ^ lp ^ ", " ^ r ^ "}" in
      pad ^ "while" ^ names ^ " " ^ wcond b ^ "\n" ^ pad ^ "  inv " ^ formula inv ^ "\n" ^ pad ^ "do\n"
      ^ cmd (ind + 2) body ^ "\n" ^ pad ^ "done"
  | CCall (r, p) -> pad ^ "call" ^ slot r ^ " " ^ p

let triple ind pre c post =
  let pad = String.make ind ' ' in
  pad ^ "{" ^ formulas pre ^ "}\n" ^ cmd (ind + 2) c ^ "\n" ^ pad ^ "{" ^ formula post ^ "}"

let wproc ind (pr : wproc) =
  let pad = String.make ind ' ' in
  pad ^ "procedure " ^ pr.pr_name ^ " modifies {" ^ String.concat ", " pr.pr_mod ^ "}\n"
  ^ triple (ind + 2) pr.pr_pre pr.pr_body pr.pr_post

let wprog (w : wprog) =
  "  Δ = " ^ decls w.w_delta ^ "\n"
  ^ String.concat "" (List.map (fun pr -> wproc 2 pr ^ "\n") w.w_procs)
  ^ (if w.w_procs = [] then "" else "  main\n")
  ^ triple 2 w.w_pre w.w_main w.w_post

(* ---- ANF with a state: the translation ---- *)

let atom = function
  | AVar x -> x
  | ANum z -> if is_neg z then "(" ^ zs z ^ ")" else zs z
  | ABool b -> string_of_bool b
  | AUnit -> "()"

let cmp = function CLt -> "<" | CLe -> "≤" | CEq -> "="

let cond = function
  | CAtom a -> atom a
  | CCmp (c, a1, a2) -> atom a1 ^ " " ^ cmp c ^ " " ^ atom a2

let prim_app p args =
  match p, args with
  | PAdd, [ a; b ] -> atom a ^ " + " ^ atom b
  | PSub, [ a; b ] -> atom a ^ " - " ^ atom b
  | PLength, [ a ] -> "length " ^ atom a
  | PGet, [ a; i ] -> "get " ^ atom a ^ " " ^ atom i
  | PSet, [ a; i; v ] -> "set " ^ atom a ^ " " ^ atom i ^ " " ^ atom v
  | PPop, [ a ] -> "pop " ^ atom a
  | _ -> prim_name p ^ "(" ^ String.concat ", " (List.map atom args) ^ ")"

let garg = function GOld y -> "old." ^ y | GGh y -> "gh." ^ y

let call_app f args ghosts =
  String.concat " " (f :: List.map atom args)
  ^ (match ghosts with [] -> "" | gs -> " {" ^ String.concat ", " (List.map garg gs) ^ "}")

let rec expr ind e =
  let pad = String.make ind ' ' in
  match e with
  | ERet a -> pad ^ atom a
  | EPrim (x, p, args, e') -> pad ^ "let " ^ x ^ " = " ^ prim_app p args ^ " in\n" ^ expr ind e'
  | ECall (x, f, args, ghosts, e') -> pad ^ "let " ^ x ^ " = " ^ call_app f args ghosts ^ " in\n" ^ expr ind e'
  | ERead (x, y, e') -> pad ^ "let " ^ x ^ " = read " ^ y ^ " in\n" ^ expr ind e'
  | EWrite (y, a, e') -> pad ^ "write " ^ y ^ " " ^ atom a ^ ";\n" ^ expr ind e'
  | EIf (c, e1, e2) ->
      pad ^ "if " ^ cond c ^ " then\n" ^ expr (ind + 2) e1 ^ "\n" ^ pad ^ "else\n" ^ expr (ind + 2) e2

let hcontract ind (c : hcontract) =
  let pad = String.make ind ' ' in
  (match c.hc_ghost with [] -> "" | g -> pad ^ "ghost " ^ decls g ^ "\n")
  ^ pad ^ "pre  " ^ formulas c.hc_pre ^ "\n" ^ pad ^ "post " ^ formula c.hc_post ^ "\n" ^ pad ^ "modifies {"
  ^ String.concat ", " c.hc_mod ^ "}"

let fundef_with (sp : hspec) (fd : fundef) =
  let params = String.concat " " (List.map (fun (x, t) -> "(" ^ x ^ " : " ^ ty t ^ ")") fd.fd_params) in
  "  " ^ fd.fd_name ^ (if params = "" then "" else " " ^ params) ^ " : " ^ ty fd.fd_ret ^ "\n"
  ^ hcontract 4 (hcontract_of sp fd.fd_name) ^ "\n  " ^ fd.fd_name ^ " =\n" ^ expr 4 fd.fd_body

let program (sp : hspec) (p : prog) = String.concat "\n" (List.map (fundef_with sp) p)

let client (cl : client) =
  "  client\n    {" ^ formulas cl.cl_pre ^ "}\n" ^ expr 6 cl.cl_body ^ "\n    {" ^ formula cl.cl_post ^ "}"

(* ---- the evaluators ---- *)

let ints l = "[" ^ String.concat "; " (List.map zs l) ^ "]"

let value = function
  | VInt z -> zs z
  | VBool b -> string_of_bool b
  | VUnit -> "()"
  | VArr l | VList l -> ints l

let store (s : store) = String.concat ", " (List.map (fun (x, v) -> x ^ " = " ^ value v) s)

let stuck = function
  | SBounds (l, i, n) -> "index " ^ zs i ^ " out of the bounds of " ^ ints l ^ " (length " ^ zs n ^ ")"
  | SEmpty -> "pop of an empty array"
  | SAbsent x -> "absent: " ^ x
  | SType what -> what

let answer = function
  | Value (v, s) -> "Value " ^ value v ^ " with " ^ store s
  | Timeout -> "Timeout"
  | Stuck why -> "Stuck: " ^ stuck why

(* ---- the heap variant ---- *)

let htriple (h : htriple) =
  "  integers " ^ String.concat ", " h.h_vars ^ "; address names " ^ String.concat ", " h.h_addrs ^ "\n"
  ^ triple 2 h.h_pre h.h_cmd h.h_post

let hstate (s : hstate) =
  String.concat ", " (List.map (fun (x, z) -> x ^ " = " ^ zs z) s.hs_vars)
  ^ "; heap " ^ String.concat ", " (List.map (fun (p, l) -> zs p ^ " ↦ " ^ ints l) s.hs_heap)

let hanswer = function HDone s -> "Done: " ^ hstate s | HStuck why -> "Stuck: " ^ stuck why
