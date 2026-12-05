(* The native reference of lecture 10, written by hand: the names and
   their forms, the checker of the language with a state in both modes,
   the Hoare contracts, algorithm 2 (the generator with the current
   names μ, its index, the checks of programs and clients), the WHILE
   commands with their numbering, the pass Known and the translation
   into ANF with the procedures of loops, algorithm 1 (wp and the checks
   of programs), the oracles over an oracle (the split of
   disequalities, a table of lemmas) and the heap variant (its checker,
   evaluator, rule of pop and check), with the exact integers of
   Zarith.

   It does not see the extract.  The logic and the solver are those of
   the native reference of lecture 9 (Liquid_native, compiled from the
   submodule as it is): formulas, terms, labels, obligations,
   counter-models, substitution, the difference solver [prove] and
   [falsifies]; the types of lecture 9 that lecture 10 imports unchanged
   (types, atoms, conditions, contracts) are re-exported from there.
   Everything else follows the files of Rocq, one section each,
   definition for definition, with the same order of the outputs and the
   same error strings, so that the two can be read side by side; diff.ml
   compares them on the examples.  The solver interface stays that of
   lecture 9: obligations in, verdicts out; a verdict here has the
   certificate type of its oracle, [unit] for the solver of lecture 9,
   which gives none.

   Not here: the inference of invariants (Infer/), the evaluator of the
   ANF language (Lang/Eval.v), the proofs. *)

module L = Liquid_native

(* ---- the logic of lecture 9 (Logic/, Lang/Syntax.v, Refine/Spec.v, Refine/Env.v) ---- *)

type term = L.term =
  | TVar of string
  | TConst of Z.t
  | TAdd of term * term
  | TSub of term * term
  | TMul of Z.t * term
  | TLen of string

type batom = L.batom = BVar of string | BConst of bool
type arg = L.arg = UInt of term | UBool of batom

type formula = L.formula =
  | FLe of term * term
  | FLt of term * term
  | FEq of term * term
  | FAtom of batom
  | FKappa of string * arg list
  | FAnd of formula * formula
  | FOr of formula * formula
  | FNot of formula

type label = L.label =
  | LResult of string
  | LPre of string * string * string
  | LMeasureNonneg of string
  | LMeasureDecr of string * string

type obligation = L.obligation = { ob_label : label; ob_hyps : formula list; ob_goal : formula }
type cmodel = L.cmodel = { cm_int : (string * Z.t) list; cm_bool : (string * bool) list; cm_len : (string * Z.t) list }
type ty = L.ty = TyInt | TyBool | TyUnit | TyArr | TyList
type atom = L.atom = AVar of string | ANum of Z.t | ABool of bool | AUnit
type cmp = L.cmp = CLt | CLe | CEq
type cond = L.cond = CAtom of atom | CCmp of cmp * atom * atom
type contract = L.contract = { c_pre : formula list; c_post : formula }

(* A simultaneous substitution, one part per namespace (Logic/Subst.v). *)
type subst = L.sub = { ints : (string * term) list; bools : (string * batom) list; arrs : (string * string) list }

let nu = L.nu
let ftrue = L.ftrue
let ffalse = L.ffalse
let is_ftrue = L.is_true
let fand = L.fand
let fconj = L.fconj
let conjuncts = L.conjuncts
let kfree = L.kfree
let fsubst = L.fsub
let subst_empty = L.empty
let add_int x t s = { s with ints = (x, t) :: s.ints }
let add_bool x b s = { s with bools = (x, b) :: s.bools }
let add_arr x a s = { s with arrs = (x, a) :: s.arrs }

(* The names of a formula, in their order, repetitions kept. *)
let rec tvars = function
  | TVar x -> [ x ]
  | TConst _ | TLen _ -> []
  | TAdd (a, b) | TSub (a, b) -> tvars a @ tvars b
  | TMul (_, t) -> tvars t

let rec tlens = function
  | TLen a -> [ a ]
  | TVar _ | TConst _ -> []
  | TAdd (a, b) | TSub (a, b) -> tlens a @ tlens b
  | TMul (_, t) -> tlens t

let bvars = function BVar x -> [ x ] | BConst _ -> []
let uvars = function UInt t -> tvars t | UBool _ -> []
let ubvars = function UInt _ -> [] | UBool b -> bvars b
let ulens = function UInt t -> tlens t | UBool _ -> []

let rec fvars = function
  | FLe (a, b) | FLt (a, b) | FEq (a, b) -> tvars a @ tvars b
  | FAtom _ -> []
  | FKappa (_, us) -> List.concat_map uvars us
  | FAnd (p, q) | FOr (p, q) -> fvars p @ fvars q
  | FNot p -> fvars p

let rec fbvars = function
  | FLe _ | FLt _ | FEq _ -> []
  | FAtom b -> bvars b
  | FKappa (_, us) -> List.concat_map ubvars us
  | FAnd (p, q) | FOr (p, q) -> fbvars p @ fbvars q
  | FNot p -> fbvars p

let rec flens = function
  | FLe (a, b) | FLt (a, b) | FEq (a, b) -> tlens a @ tlens b
  | FAtom _ -> []
  | FKappa (_, us) -> List.concat_map ulens us
  | FAnd (p, q) | FOr (p, q) -> flens p @ flens q
  | FNot p -> flens p

let memb x xs = List.mem x xs
let subset xs ys = List.for_all (fun x -> memb x ys) xs
let fnames p = fvars p @ fbvars p @ flens p

(* A formula over the names of a typing context, without unknowns. *)
let formula_ok (ctx : (string * ty) list) p = L.formula_ok [] (L.scope_of ctx) p

(* Verdicts with the certificates of their oracle; the solver of
   lecture 9 gives none. *)
type 'c verdict = Proved of 'c | Refuted of cmodel | Unknown of string

let prove (ob : obligation) : unit verdict =
  match L.prove ob with L.NProved -> Proved () | L.NRefuted m -> Refuted m | L.NUnknown why -> Unknown why

let falsifies = L.falsifies
let is_proved = function Proved _ -> true | Refuted _ | Unknown _ -> false
let judge oracle obs = List.map (fun ob -> (ob, oracle ob)) obs
let all_proved r = List.for_all (fun (_, v) -> is_proved v) r
let accepted r = match r with Ok l -> all_proved l | Error _ -> false
let client_scope = "client"

(* Results: Ok, or the error string of Rocq. *)
let ( let* ) = Result.bind
let require b why = if b then Ok () else Error why

let rec mapM f = function
  | [] -> Ok []
  | x :: xs ->
      let* y = f x in
      let* ys = mapM f xs in
      Ok (y :: ys)

let assoc x l = List.assoc_opt x l
let has x l = List.mem_assoc x l

let rec distinct = function [] -> true | x :: xs -> (not (List.mem x xs)) && distinct xs

(* ---- names (Lang/Names.v) ---- *)

let has_dot s = String.contains s '.'
let plain s = s <> "" && not (has_dot s)

(* The split at the last dot. *)
let split_last s =
  match String.rindex_opt s '.' with
  | Some i -> Some (String.sub s 0 i, String.sub s (i + 1) (String.length s - i - 1))
  | None -> None

let dotted p y = p ^ "." ^ y

(* A nonempty string of the digits 0–9, leading zeros allowed. *)
let decimal_of s =
  if s <> "" && String.for_all (fun c -> '0' <= c && c <= '9') s then Some (Z.of_string s) else None

let is_decimal s = Option.is_some (decimal_of s)
let decimal (n : int) = string_of_int n
let reserved x = x = "old" || x = "gh" || x = nu
let var_name y = plain y && not (is_decimal y)

let numbered pre s =
  match split_last s with Some (p, n) -> p = pre && is_decimal n | None -> false

let copy_base r = (plain r && not (reserved r)) || numbered "cl" r
let rd_name n = dotted "rd" (decimal n)
let cl_name n = dotted "cl" (decimal n)
let tmp_name n = dotted "tmp" (decimal n)
let loop_name j = dotted "loop" (decimal j)
let copy_name r y = dotted r y
let old_name y = dotted "old" y
let gh_name y = dotted "gh" y

type kind =
  | KPlain
  | KRd of Z.t
  | KCl of Z.t
  | KTmp of Z.t
  | KLoop of Z.t
  | KCopy of string * string
  | KOld of string
  | KGh of string
  | KOther

let classify s =
  if plain s then KPlain
  else
    match split_last s with
    | Some (p, y) -> (
        match decimal_of y with
        | Some n ->
            if p = "rd" then KRd n
            else if p = "cl" then KCl n
            else if p = "tmp" then KTmp n
            else if p = "loop" then KLoop n
            else KOther
        | None ->
            if not (plain y) then KOther
            else if p = "old" then KOld y
            else if p = "gh" then KGh y
            else if copy_base p then KCopy (p, y)
            else KOther)
    | None -> KOther

type mode = MUser | MTrans

let trans_only = function MTrans -> true | MUser -> false

let let_ok m x =
  match classify x with
  | KPlain -> not (reserved x)
  | KRd _ | KCl _ | KTmp _ -> trans_only m
  | _ -> false

let proc_ok m f = match classify f with KPlain -> not (reserved f) | KLoop _ -> trans_only m | _ -> false
let var_ok y = var_name y && not (reserved y)

(* ---- the language with a state (Lang/Syntax.v, Lang/Store.v) ---- *)

type prim = PAdd | PSub | PLength | PGet | PSet | PPop

type expr =
  | ERet of atom
  | EPrim of string * prim * atom list * expr
  | ECall of string * string * atom list * string list * expr  (* let x = f(args; ghosts) in e *)
  | ERead of string * string * expr
  | EWrite of string * atom * expr
  | EIf of cond * expr * expr

type fundef = { fd_name : string; fd_params : (string * ty) list; fd_ret : ty; fd_body : expr }
type prog = fundef list
type senv = (string * ty) list

let state_type (delta : senv) y = match assoc y delta with Some t -> t | None -> TyUnit

let find_fun f (p : prog) = List.find_opt (fun fd -> fd.fd_name = f) p

let prim_name = function
  | PAdd -> "+" | PSub -> "-" | PLength -> "length" | PGet -> "get" | PSet -> "set" | PPop -> "pop"

let state_ty = function TyInt | TyArr -> true | TyBool | TyUnit | TyList -> false

(* The first binding of [x] updated; [None] when there is none. *)
let rec assoc_update x v m =
  match m with
  | [] -> None
  | (y, w) :: m' -> (
      if x = y then Some ((y, v) :: m')
      else match assoc_update x v m' with Some m'' -> Some ((y, w) :: m'') | None -> None)

(* ---- Hoare contracts (HoareTy/Spec.v) ---- *)

type hcontract = { hc_ghost : (string * ty) list; hc_pre : formula list; hc_post : formula; hc_mod : string list }
type hspec = (string * hcontract) list
type client = { cl_pre : formula list; cl_body : expr; cl_post : formula }

let default_hc = { hc_ghost = []; hc_pre = []; hc_post = ftrue; hc_mod = [] }
let hcontract_of (sp : hspec) f = match assoc f sp with Some c -> c | None -> default_hc

let prim_params = function
  | PAdd | PSub -> [ ("x", TyInt); ("y", TyInt) ]
  | PLength | PPop -> [ ("a", TyArr) ]
  | PGet -> [ ("a", TyArr); ("i", TyInt) ]
  | PSet -> [ ("a", TyArr); ("i", TyInt); ("v", TyInt) ]

let in_bounds_f = FAnd (FLe (TConst Z.zero, TVar "i"), FLt (TVar "i", TLen "a"))

let prim_contract p =
  let v x = TVar x in
  match p with
  | PAdd -> { c_pre = [ ftrue; ftrue ]; c_post = FEq (v nu, TAdd (v "x", v "y")) }
  | PSub -> { c_pre = [ ftrue; ftrue ]; c_post = FEq (v nu, TSub (v "x", v "y")) }
  | PLength -> { c_pre = [ ftrue ]; c_post = FAnd (FEq (v nu, TLen "a"), FLe (TConst Z.zero, v nu)) }
  | PGet -> { c_pre = [ ftrue; in_bounds_f ]; c_post = ftrue }
  | PSet -> { c_pre = [ ftrue; in_bounds_f; ftrue ]; c_post = FEq (TLen nu, TLen "a") }
  | PPop -> { c_pre = [ FLt (TConst Z.zero, TLen "a") ]; c_post = FEq (TLen nu, TSub (TLen "a", TConst Z.one)) }

let old_ctx (delta : senv) = List.map (fun (y, t) -> (old_name y, t)) delta
let pre_ctx ps g (delta : senv) = ps @ g @ delta
let post_ctx ps g t (delta : senv) = ((nu, t) :: ps) @ g @ delta @ old_ctx delta

let hcontract_ok delta ps t c =
  List.for_all (formula_ok (pre_ctx ps c.hc_ghost delta)) c.hc_pre
  && formula_ok (post_ctx ps c.hc_ghost t delta) c.hc_post
  && List.for_all (fun y -> has y delta) c.hc_mod

let spec_ok delta (sp : hspec) (p : prog) =
  distinct (List.map fst sp)
  && List.for_all (fun (f, _) -> Option.is_some (find_fun f p)) sp
  && List.for_all (fun fd -> hcontract_ok delta fd.fd_params fd.fd_ret (hcontract_of sp fd.fd_name)) p

let rec writes_within sp xs = function
  | ERet _ -> true
  | EPrim (_, _, _, e) | ERead (_, _, e) -> writes_within sp xs e
  | ECall (_, f, _, _, e) -> subset (hcontract_of sp f).hc_mod xs && writes_within sp xs e
  | EWrite (y, _, e) -> subset [ y ] xs && writes_within sp xs e
  | EIf (_, e1, e2) -> writes_within sp xs e1 && writes_within sp xs e2

let mods_ok sp (p : prog) = List.for_all (fun fd -> writes_within sp (hcontract_of sp fd.fd_name).hc_mod fd.fd_body) p

(* ---- the checker (Lang/Typing.v) ---- *)

let prim_sig = function
  | PAdd | PSub -> ([ TyInt; TyInt ], TyInt)
  | PLength -> ([ TyArr ], TyInt)
  | PGet -> ([ TyArr; TyInt ], TyInt)
  | PSet -> ([ TyArr; TyInt; TyInt ], TyArr)
  | PPop -> ([ TyArr ], TyArr)

let atom_ty g = function AVar x -> assoc x g | ANum _ -> Some TyInt | ABool _ -> Some TyBool | AUnit -> Some TyUnit

let rec atoms_ty g = function
  | [] -> Some []
  | a :: args -> ( match atom_ty g a, atoms_ty g args with Some t, Some ts -> Some (t :: ts) | _ -> None)

let args_ok g args ts = match atoms_ty g args with Some us -> us = ts | None -> false

let cond_ok g = function
  | CAtom a -> args_ok g [ a ] [ TyBool ]
  | CCmp (_, a1, a2) -> args_ok g [ a1; a2 ] [ TyInt; TyInt ]

let fresh_ok m (delta : senv) g x = let_ok m x && (not (has x g)) && not (has x delta)
let ghosts_of sp f = (hcontract_of sp f).hc_ghost

(* The type of a ghost argument: [old.y] of the enclosing procedure, or
   a ghost parameter [gh.y] of the caller. *)
let ghost_arg_ty (delta : senv) inproc gh g =
  match classify g with KOld y -> if inproc then assoc y delta else None | KGh _ -> assoc g gh | _ -> None

let rec ghost_args_ok delta inproc gh gs hs =
  match gs, hs with
  | [], [] -> true
  | g :: gs', (_, t) :: hs' ->
      (match ghost_arg_ty delta inproc gh g with Some u -> u = t | None -> false)
      && ghost_args_ok delta inproc gh gs' hs'
  | _ -> false

let rec ty_expr m (p : prog) sp (delta : senv) inproc gh g e =
  let go = ty_expr m p sp delta inproc gh in
  match e with
  | ERet a -> ( match atom_ty g a with Some t -> Ok t | None -> Error "unbound variable")
  | EPrim (x, op, args, e') ->
      let ts, t = prim_sig op in
      let* () = require (args_ok g args ts) ("arguments of " ^ prim_name op) in
      let* () = require (fresh_ok m delta g x) ("name not fresh: " ^ x) in
      go ((x, t) :: g) e'
  | ECall (x, f, args, gs, e') -> (
      match find_fun f p with
      | None -> Error ("unknown function " ^ f)
      | Some fd ->
          let* () = require (args_ok g args (List.map snd fd.fd_params)) ("arguments of " ^ f) in
          let* () = require (ghost_args_ok delta inproc gh gs (ghosts_of sp f)) ("ghost arguments of " ^ f) in
          let* () = require (fresh_ok m delta g x) ("name not fresh: " ^ x) in
          let* () = require (copy_base x) ("result of a call, not a base of copies: " ^ x) in
          go ((x, fd.fd_ret) :: g) e')
  | ERead (x, y, e') -> (
      match assoc y delta with
      | None -> Error ("not a state variable: " ^ y)
      | Some t ->
          let* () = require (fresh_ok m delta g x) ("name not fresh: " ^ x) in
          go ((x, t) :: g) e')
  | EWrite (y, a, e') -> (
      match assoc y delta with
      | None -> Error ("not a state variable: " ^ y)
      | Some t ->
          let* () = require (args_ok g [ a ] [ t ]) ("value written to " ^ y) in
          go g e')
  | EIf (c, e1, e2) ->
      let* () = require (cond_ok g c) "condition" in
      let* t1 = go g e1 in
      let* t2 = go g e2 in
      let* () = require (t1 = t2) "branches of different types" in
      Ok t1

let param_ty = function TyList -> false | TyInt | TyBool | TyUnit | TyArr -> true
let delta_ok (delta : senv) = distinct (List.map fst delta) && List.for_all (fun (y, t) -> var_ok y && state_ty t) delta

let ghosts_ok (delta : senv) gh =
  distinct (List.map fst gh)
  && List.for_all
       (fun (g, t) -> match classify g with KGh y -> ( match assoc y delta with Some u -> u = t | None -> false) | _ -> false)
       gh

let params_ok (delta : senv) ps =
  distinct (List.map fst ps) && List.for_all (fun (x, t) -> var_ok x && (not (has x delta)) && param_ty t) ps

let ty_fun m p sp delta fd =
  let gh = ghosts_of sp fd.fd_name in
  let* () = require (params_ok delta fd.fd_params) ("parameters of " ^ fd.fd_name) in
  let* () = require (param_ty fd.fd_ret) ("result type of " ^ fd.fd_name) in
  let* () = require (ghosts_ok delta gh) ("ghost parameters of " ^ fd.fd_name) in
  let* t = ty_expr m p sp delta true gh fd.fd_params fd.fd_body in
  require (t = fd.fd_ret) ("result of " ^ fd.fd_name)

let no_ghosts m sp (p : prog) =
  match m with MUser -> List.for_all (fun fd -> ghosts_of sp fd.fd_name = []) p | MTrans -> true

let ty_prog m delta sp (p : prog) =
  let* () = require (delta_ok delta) "state variables" in
  let* () = require (distinct (List.map (fun fd -> fd.fd_name) p)) "function names" in
  let* () = require (List.for_all (fun fd -> proc_ok m fd.fd_name) p) "function names" in
  let* () = require (no_ghosts m sp p) "ghost parameters in user mode" in
  let* _ = mapM (ty_fun m p sp delta) p in
  Ok ()

let client_scoped delta cl = List.for_all (formula_ok delta) cl.cl_pre && formula_ok delta cl.cl_post

let ty_client m delta sp p cl =
  let* () = require (client_scoped delta cl) "scope of the client" in
  ty_expr m p sp delta false [] [] cl.cl_body

(* ---- the generator of algorithm 2 (HoareTy/Gen.v) ---- *)

(* The current names μ: the atom holding every state variable now. *)
type cur = (string * atom) list

let cur_get (mu : cur) y = match assoc y mu with Some a -> a | None -> AVar y
let cur_set (mu : cur) y a : cur = (y, a) :: mu
let cur_call (mu : cur) r xs : cur = List.map (fun y -> (y, AVar (copy_name r y))) xs @ mu

(* Atoms in the logic, with the fallbacks of Rocq for ill-typed atoms. *)
let aterm = function AVar x -> TVar x | ANum z -> TConst z | ABool _ | AUnit -> TConst Z.zero
let abatom = function AVar x -> BVar x | ABool b -> BConst b | ANum _ | AUnit -> BConst false

let bind_atom x t a s =
  match t, a with
  | TyInt, _ -> add_int x (aterm a) s
  | TyBool, _ -> add_bool x (abatom a) s
  | (TyArr | TyList), AVar y -> add_arr x y s
  | _ -> s

let rec inst_subst ps args =
  match ps, args with (x, t) :: ps', a :: args' -> bind_atom x t a (inst_subst ps' args') | _ -> subst_empty

let res_subst t r s = bind_atom nu t (AVar r) s
let pre_inst c ps args = fconj (List.map (fsubst (inst_subst ps args)) c.c_pre)
let post_inst c ps ret args r = fsubst (res_subst ret r (inst_subst ps args)) c.c_post
let atom_type g a = match atom_ty g a with Some t -> t | None -> TyUnit

let cond_formula = function
  | CAtom a -> FAtom (abatom a)
  | CCmp (CLt, a1, a2) -> FLt (aterm a1, aterm a2)
  | CCmp (CLe, a1, a2) -> FLe (aterm a1, aterm a2)
  | CCmp (CEq, a1, a2) -> FEq (aterm a1, aterm a2)

let extend phi h = if is_ftrue h then phi else phi @ [ h ]
let emit l h g = if is_ftrue g then [] else [ { ob_label = l; ob_hyps = h; ob_goal = g } ]

let rec bind_state (delta : senv) name img s =
  match delta with [] -> s | (y, t) :: delta' -> bind_atom (name y) t (img y) (bind_state delta' name img s)

let ghost_atom g = match classify g with KOld y -> AVar y | _ -> AVar g

let rec bind_ghosts gh gs s =
  match gh, gs with
  | (g, t) :: gh', ga :: gs' -> bind_atom g t (ghost_atom ga) (bind_ghosts gh' gs' s)
  | _ -> s

let ident y = y

(* The goal at [return a]: ψ[a/ν, μ(x)/x, x/old.x]. *)
let ret_goal delta mu t a psi =
  fsubst (bind_atom nu t a (bind_state delta ident (cur_get mu) (bind_state delta old_name (fun y -> AVar y) subst_empty))) psi

let read_hyp t r a =
  match t, a with
  | TyInt, _ -> FEq (TVar r, aterm a)
  | TyArr, AVar z -> FEq (TLen r, TLen z)
  | _ -> ftrue

let call_args ps args gh gs = bind_ghosts gh gs (inst_subst ps args)

let call_pre delta mu c ps args gs =
  fconj (List.map (fsubst (bind_state delta ident (cur_get mu) (call_args ps args c.hc_ghost gs))) c.hc_pre)

let call_post delta mu mu' c ps t args gs r =
  fsubst
    (res_subst t r
       (bind_state delta ident (cur_get mu') (bind_state delta old_name (cur_get mu) (call_args ps args c.hc_ghost gs))))
    c.hc_post

let rec gen (p : prog) sp delta scope g mu phi e psi =
  let go = gen p sp delta scope in
  match e with
  | ERet a -> emit (LResult scope) phi (ret_goal delta mu (atom_type g a) a psi)
  | EPrim (x, op, args, e') ->
      let c = prim_contract op and t = snd (prim_sig op) in
      emit (LPre (scope, prim_name op, x)) phi (pre_inst c (prim_params op) args)
      @ go ((x, t) :: g) mu (extend phi (post_inst c (prim_params op) t args x)) e' psi
  | ECall (x, f, args, gs, e') -> (
      match find_fun f p with
      | Some fd ->
          let c = hcontract_of sp f in
          let mu' = cur_call mu x c.hc_mod in
          emit (LPre (scope, f, x)) phi (call_pre delta mu c fd.fd_params args gs)
          @ go ((x, fd.fd_ret) :: g) mu' (extend phi (call_post delta mu mu' c fd.fd_params fd.fd_ret args gs x)) e' psi
      | None -> emit (LPre (scope, f, x)) phi ffalse)
  | ERead (x, y, e') ->
      let t = state_type delta y in
      go ((x, t) :: g) mu (extend phi (read_hyp t x (cur_get mu y))) e' psi
  | EWrite (y, a, e') -> go g (cur_set mu y a) phi e' psi
  | EIf (c, e1, e2) -> go g mu (extend phi (cond_formula c)) e1 psi @ go g mu (extend phi (FNot (cond_formula c))) e2 psi

(* ---- the index (HoareTy/Index.v, Logic/Wpf.v, Refine/Wp.v of lecture 9) ---- *)

type wpf = WGoal of label * formula | WAnd of wpf * wpf | WImp of formula * wpf | WAll of string * wpf

let rec flatten h = function
  | WGoal (l, g) -> emit l h g
  | WAnd (w1, w2) -> flatten h w1 @ flatten h w2
  | WImp (p, w) -> flatten (extend h p) w
  | WAll (_, w) -> flatten h w

let rec walls xs w = match xs with [] -> w | x :: xs' -> WAll (x, walls xs' w)

let rec windex (p : prog) sp delta scope g mu e psi =
  let go = windex p sp delta scope in
  match e with
  | ERet a -> WGoal (LResult scope, ret_goal delta mu (atom_type g a) a psi)
  | EPrim (x, op, args, e') ->
      let c = prim_contract op and t = snd (prim_sig op) in
      WAnd
        ( WGoal (LPre (scope, prim_name op, x), pre_inst c (prim_params op) args),
          WAll (x, WImp (post_inst c (prim_params op) t args x, go ((x, t) :: g) mu e' psi)) )
  | ECall (x, f, args, gs, e') -> (
      match find_fun f p with
      | Some fd ->
          let c = hcontract_of sp f in
          let mu' = cur_call mu x c.hc_mod in
          WAnd
            ( WGoal (LPre (scope, f, x), call_pre delta mu c fd.fd_params args gs),
              WAll
                ( x,
                  walls (List.map (copy_name x) c.hc_mod)
                    (WImp (call_post delta mu mu' c fd.fd_params fd.fd_ret args gs x, go ((x, fd.fd_ret) :: g) mu' e' psi)) ) )
      | None -> WGoal (LPre (scope, f, x), ffalse))
  | ERead (x, y, e') ->
      let t = state_type delta y in
      WAll (x, WImp (read_hyp t x (cur_get mu y), go ((x, t) :: g) mu e' psi))
  | EWrite (y, a, e') -> go g (cur_set mu y a) e' psi
  | EIf (c, e1, e2) -> WAnd (WImp (cond_formula c, go g mu e1 psi), WImp (FNot (cond_formula c), go g mu e2 psi))

(* ---- algorithm 2 (HoareTy/Check.v) ---- *)

let pre_hyps c = List.fold_left extend [] c.hc_pre

let fun_obligations delta sp p fd =
  let c = hcontract_of sp fd.fd_name in
  gen p sp delta fd.fd_name fd.fd_params [] (pre_hyps c) fd.fd_body c.hc_post

let prog_obligations delta sp p = List.concat_map (fun_obligations delta sp p) p
let client_obligations delta sp p cl = gen p sp delta client_scope [] [] (List.fold_left extend [] cl.cl_pre) cl.cl_body cl.cl_post

let prog_ok m delta sp p =
  let* () = ty_prog m delta sp p in
  let* () = require (spec_ok delta sp p) "the contracts: scope or sorts" in
  require (mods_ok sp p) "modifies"

let check_prog oracle m delta sp p =
  let* () = prog_ok m delta sp p in
  Ok (judge oracle (prog_obligations delta sp p))

let check_client oracle m delta sp p cl =
  let* () = prog_ok m delta sp p in
  let* _ = ty_client m delta sp p cl in
  Ok (judge oracle (client_obligations delta sp p cl))

(* ---- WHILE commands (While/Syntax.v) ---- *)

type wterm = WVar of string | WNum of Z.t | WAdd of wterm * wterm | WSub of wterm * wterm | WLen of string | WGet of string * string * wterm
type wcond = WLt of wterm * wterm | WLe of wterm * wterm | WEq of wterm * wterm

type cmd =
  | CSkip
  | CAssign of string * wterm
  | CSet of string * wterm * wterm
  | CPop of string
  | CSeq of cmd * cmd
  | CIf of wcond * cmd * cmd
  | CWhile of string * string * wcond * formula * cmd  (* result cl.N, procedure loop.j, condition, invariant, body *)
  | CCall of string * string

type wproc = { pr_name : string; pr_pre : formula list; pr_post : formula; pr_mod : string list; pr_body : cmd }
type wprog = { w_delta : senv; w_procs : wproc list; w_pre : formula list; w_main : cmd; w_post : formula }

let rec pure = function
  | WGet _ -> false
  | WAdd (t1, t2) | WSub (t1, t2) -> pure t1 && pure t2
  | WVar _ | WNum _ | WLen _ -> true

let rec pterm = function
  | WVar x -> TVar x
  | WNum z -> TConst z
  | WAdd (t1, t2) -> TAdd (pterm t1, pterm t2)
  | WSub (t1, t2) -> TSub (pterm t1, pterm t2)
  | WLen a -> TLen a
  | WGet (r, _, _) -> TVar r

let cond_pure = function WLt (t1, t2) | WLe (t1, t2) | WEq (t1, t2) -> pure t1 && pure t2

(* The invariants written in a command, nested loops included. *)
let rec invs = function
  | CWhile (_, _, _, inv, body) -> inv :: invs body
  | CSeq (c1, c2) | CIf (_, c1, c2) -> invs c1 @ invs c2
  | CSkip | CAssign _ | CSet _ | CPop _ | CCall _ -> []

let wcond_formula = function
  | WLt (t1, t2) -> FLt (pterm t1, pterm t2)
  | WLe (t1, t2) -> FLe (pterm t1, pterm t2)
  | WEq (t1, t2) -> FEq (pterm t1, pterm t2)

(* ---- what a command changes (While/Mod.v) ---- *)

let find_proc p procs = List.find_opt (fun pr -> pr.pr_name = p) procs
let proc_mod procs p = match find_proc p procs with Some pr -> pr.pr_mod | None -> []

let rec wmod procs = function
  | CSkip -> []
  | CAssign (x, _) -> [ x ]
  | CSet (a, _, _) | CPop a -> [ a ]
  | CSeq (c1, c2) | CIf (_, c1, c2) -> wmod procs c1 @ wmod procs c2
  | CWhile (_, _, _, _, c) -> wmod procs c
  | CCall (_, p) -> proc_mod procs p

(* Without repetitions, the last occurrence of each name kept, as
   [nodup] of the standard library. *)
let rec nodup = function [] -> [] | x :: xs -> if List.mem x xs then nodup xs else x :: nodup xs

let wmods procs c = nodup (wmod procs c)

(* ---- the pass Known (While/Known.v) ---- *)

let kill xs k = List.filter (fun p -> not (List.exists (fun y -> memb y xs) (fnames p))) k
let inter k1 k2 = List.filter (fun p -> List.mem p k2) k1

type rtable = (string * formula list) list

let known_R (rs : rtable) lp = match assoc lp rs with Some r -> r | None -> []

let assign_fact delta x t k =
  match state_type delta x with
  | TyInt -> if pure t && not (memb x (tvars (pterm t))) then extend k (FEq (TVar x, pterm t)) else k
  | _ -> k

let rec known procs delta k c : formula list * rtable =
  match c with
  | CSkip -> (k, [])
  | CAssign (x, t) -> (assign_fact delta x t (kill [ x ] k), [])
  | CSet (a, _, _) | CPop a -> (kill [ a ] k, [])
  | CSeq (c1, c2) ->
      let k1, t1 = known procs delta k c1 in
      let k2, t2 = known procs delta k1 c2 in
      (k2, t1 @ t2)
  | CIf (b, c1, c2) ->
      let k1, t1 = known procs delta (extend k (wcond_formula b)) c1 in
      let k2, t2 = known procs delta (extend k (FNot (wcond_formula b))) c2 in
      (inter k1 k2, t1 @ t2)
  | CWhile (_, lp, b, inv, body) ->
      let r = kill (wmod procs body) k in
      let _, t = known procs delta (extend (extend r inv) (wcond_formula b)) body in
      (extend (extend r inv) (FNot (wcond_formula b)), (lp, r) :: t)
  | CCall (_, p) -> (kill (proc_mod procs p) k, [])

let entry_eq y t = match t with TyArr -> FEq (TLen y, TLen (old_name y)) | _ -> FEq (TVar y, TVar (old_name y))
let entry_hyps (delta : senv) = List.map (fun (y, t) -> entry_eq y t) delta
let proc_pre w pr = pr.pr_pre @ entry_hyps w.w_delta
let main_Rs w = snd (known w.w_procs w.w_delta w.w_pre w.w_main)
let proc_Rs w pr = snd (known w.w_procs w.w_delta (proc_pre w pr) pr.pr_body)

(* ---- numbering (While/Number.v) ---- *)

type counters = { n_rd : int; n_cl : int; n_loop : int }

let with_rd k n = { k with n_rd = n }

let rec num_term t n =
  match t with
  | WVar _ | WNum _ | WLen _ -> (t, n)
  | WAdd (t1, t2) ->
      let t1', n1 = num_term t1 n in
      let t2', n2 = num_term t2 n1 in
      (WAdd (t1', t2'), n2)
  | WSub (t1, t2) ->
      let t1', n1 = num_term t1 n in
      let t2', n2 = num_term t2 n1 in
      (WSub (t1', t2'), n2)
  | WGet (_, a, i) ->
      let i', n1 = num_term i n in
      (WGet (rd_name n1, a, i'), n1 + 1)

let num_cond b n =
  let two mk t1 t2 =
    let t1', n1 = num_term t1 n in
    let t2', n2 = num_term t2 n1 in
    (mk t1' t2', n2)
  in
  match b with
  | WLt (t1, t2) -> two (fun a b -> WLt (a, b)) t1 t2
  | WLe (t1, t2) -> two (fun a b -> WLe (a, b)) t1 t2
  | WEq (t1, t2) -> two (fun a b -> WEq (a, b)) t1 t2

let rec num_cmd c k =
  match c with
  | CSkip | CPop _ -> (c, k)
  | CAssign (x, t) ->
      let t', n = num_term t k.n_rd in
      (CAssign (x, t'), with_rd k n)
  | CSet (a, i, t) ->
      let i', n1 = num_term i k.n_rd in
      let t', n2 = num_term t n1 in
      (CSet (a, i', t'), with_rd k n2)
  | CSeq (c1, c2) ->
      let c1', k1 = num_cmd c1 k in
      let c2', k2 = num_cmd c2 k1 in
      (CSeq (c1', c2'), k2)
  | CIf (b, c1, c2) ->
      let b', n = num_cond b k.n_rd in
      let c1', k1 = num_cmd c1 (with_rd k n) in
      let c2', k2 = num_cmd c2 k1 in
      (CIf (b', c1', c2'), k2)
  | CWhile (_, _, b, inv, body) ->
      let r = cl_name k.n_cl and lp = loop_name k.n_loop in
      let b', n = num_cond b k.n_rd in
      let body', k1 = num_cmd body { n_rd = n; n_cl = k.n_cl + 1; n_loop = k.n_loop + 1 } in
      (CWhile (r, lp, b', inv, body'), k1)
  | CCall (_, p) -> (CCall (cl_name k.n_cl, p), { k with n_cl = k.n_cl + 1 })

let num_proc pr k =
  let body, k1 = num_cmd pr.pr_body k in
  ({ pr with pr_body = body }, k1)

let rec num_procs procs k =
  match procs with
  | [] -> ([], k)
  | pr :: procs' ->
      let pr', k1 = num_proc pr k in
      let procs'', k2 = num_procs procs' k1 in
      (pr' :: procs'', k2)

let number w =
  let procs, k = num_procs w.w_procs { n_rd = 0; n_cl = 0; n_loop = 0 } in
  let main, _ = num_cmd w.w_main k in
  { w with w_procs = procs; w_main = main }

(* ---- the translation (While/Translate.v) ---- *)

let rec loop_facts rs = function
  | CWhile (_, lp, _, inv, body) -> (inv :: known_R rs lp) @ loop_facts rs body
  | CSeq (c1, c2) | CIf (_, c1, c2) -> loop_facts rs c1 @ loop_facts rs c2
  | CSkip | CAssign _ | CSet _ | CPop _ | CCall _ -> []

let uses_old fs y = List.exists (fun f -> memb (old_name y) (fnames f)) fs
let ghost_vars (delta : senv) rs c : senv = List.filter (fun (y, _) -> uses_old (loop_facts rs c) y) delta
let ghost_params (gv : senv) = List.map (fun (y, t) -> (gh_name y, t)) gv

let old_to_gh (gv : senv) =
  List.fold_right
    (fun (y, t) s -> match t with TyArr -> add_arr (old_name y) (gh_name y) s | _ -> add_int (old_name y) (TVar (gh_name y)) s)
    gv subst_empty

let ghost_args inloop (gv : senv) = List.map (fun (y, _) -> if inloop then gh_name y else old_name y) gv

(* A term evaluated into an atom, handed to [k] with the next free
   number of a temporary. *)
let rec tr_term t n (k : atom -> int -> expr) =
  match t with
  | WVar x -> ERead (tmp_name n, x, k (AVar (tmp_name n)) (n + 1))
  | WNum z -> k (ANum z) n
  | WAdd (t1, t2) ->
      tr_term t1 n (fun a1 n1 ->
          tr_term t2 n1 (fun a2 n2 -> EPrim (tmp_name n2, PAdd, [ a1; a2 ], k (AVar (tmp_name n2)) (n2 + 1))))
  | WSub (t1, t2) ->
      tr_term t1 n (fun a1 n1 ->
          tr_term t2 n1 (fun a2 n2 -> EPrim (tmp_name n2, PSub, [ a1; a2 ], k (AVar (tmp_name n2)) (n2 + 1))))
  | WLen a ->
      ERead (tmp_name n, a, EPrim (tmp_name (n + 1), PLength, [ AVar (tmp_name n) ], k (AVar (tmp_name (n + 1))) (n + 2)))
  | WGet (r, a, i) ->
      tr_term i n (fun ai n1 -> ERead (tmp_name n1, a, EPrim (r, PGet, [ AVar (tmp_name n1); ai ], k (AVar r) (n1 + 1))))

let tr_cond b n (k : cond -> int -> expr) =
  let two c t1 t2 = tr_term t1 n (fun a1 n1 -> tr_term t2 n1 (fun a2 n2 -> k (CCmp (c, a1, a2)) n2)) in
  match b with WLt (t1, t2) -> two CLt t1 t2 | WLe (t1, t2) -> two CLe t1 t2 | WEq (t1, t2) -> two CEq t1 t2

let rec tr delta rs inloop c n (k : int -> expr) =
  let go = tr delta rs inloop in
  match c with
  | CSkip -> k n
  | CAssign (x, t) -> tr_term t n (fun a n1 -> EWrite (x, a, k n1))
  | CPop a ->
      ERead
        ( tmp_name n,
          a,
          EPrim (tmp_name (n + 1), PPop, [ AVar (tmp_name n) ], EWrite (a, AVar (tmp_name (n + 1)), k (n + 2))) )
  | CSet (a, i, t) ->
      tr_term i n (fun ai n1 ->
          tr_term t n1 (fun av n2 ->
              ERead
                ( tmp_name n2,
                  a,
                  EPrim
                    ( tmp_name (n2 + 1),
                      PSet,
                      [ AVar (tmp_name n2); ai; av ],
                      EWrite (a, AVar (tmp_name (n2 + 1)), k (n2 + 2)) ) )))
  | CSeq (c1, c2) -> go c1 n (fun n1 -> go c2 n1 k)
  | CIf (b, c1, c2) -> tr_cond b n (fun cnd n1 -> EIf (cnd, go c1 n1 k, go c2 n1 k))
  | CCall (r, p) -> ECall (r, p, [], [], k n)
  | CWhile (r, lp, _, _, _) -> ECall (r, lp, [], ghost_args inloop (ghost_vars delta rs c), k n)

let loop_contract procs delta rs c =
  match c with
  | CWhile (_, lp, b, inv, body) ->
      let gv = ghost_vars delta rs c in
      let s = old_to_gh gv in
      { hc_ghost = ghost_params gv;
        hc_pre = List.map (fsubst s) (inv :: known_R rs lp);
        hc_post = fsubst s (fand inv (FNot (wcond_formula b)));
        hc_mod = wmods procs body }
  | _ -> default_hc

let loop_body delta rs c =
  match c with
  | CWhile (r, lp, b, _, body) ->
      let gs = List.map fst (ghost_params (ghost_vars delta rs c)) in
      tr_cond b 0 (fun cnd n1 ->
          EIf (cnd, tr delta rs true body n1 (fun _ -> ECall (r, lp, [], gs, ERet AUnit)), ERet AUnit))
  | _ -> ERet AUnit

let rec tr_loops procs delta rs c =
  match c with
  | CWhile (_, lp, _, _, body) ->
      ({ fd_name = lp; fd_params = []; fd_ret = TyUnit; fd_body = loop_body delta rs c }, (lp, loop_contract procs delta rs c))
      :: tr_loops procs delta rs body
  | CSeq (c1, c2) | CIf (_, c1, c2) -> tr_loops procs delta rs c1 @ tr_loops procs delta rs c2
  | CSkip | CAssign _ | CSet _ | CPop _ | CCall _ -> []

let tr_contract pr = (pr.pr_name, { hc_ghost = []; hc_pre = pr.pr_pre; hc_post = pr.pr_post; hc_mod = pr.pr_mod })

let tr_proc w pr =
  { fd_name = pr.pr_name; fd_params = []; fd_ret = TyUnit;
    fd_body = tr w.w_delta (proc_Rs w pr) false pr.pr_body 0 (fun _ -> ERet AUnit) }

let all_loops w =
  List.concat_map (fun pr -> tr_loops w.w_procs w.w_delta (proc_Rs w pr) pr.pr_body) w.w_procs
  @ tr_loops w.w_procs w.w_delta (main_Rs w) w.w_main

(* The contracts, the procedures and the client of a numbered program. *)
let translate w : hspec * prog * client =
  let loops = all_loops w in
  ( List.map tr_contract w.w_procs @ List.map snd loops,
    List.map (tr_proc w) w.w_procs @ List.map fst loops,
    { cl_pre = w.w_pre; cl_body = tr w.w_delta (main_Rs w) false w.w_main 0 (fun _ -> ERet AUnit); cl_post = w.w_post } )

(* ---- terms in algorithm 1 (Vc/Term.v) ---- *)

let bounds u a = FAnd (FLe (TConst Z.zero, u), FLt (u, TLen a))

let rec wp_term scope t (k : term -> wpf) =
  match t with
  | WVar x -> k (TVar x)
  | WNum z -> k (TConst z)
  | WAdd (t1, t2) -> wp_term scope t1 (fun u1 -> wp_term scope t2 (fun u2 -> k (TAdd (u1, u2))))
  | WSub (t1, t2) -> wp_term scope t1 (fun u1 -> wp_term scope t2 (fun u2 -> k (TSub (u1, u2))))
  | WLen a -> k (TLen a)
  | WGet (r, a, i) -> wp_term scope i (fun u -> WAnd (WGoal (LPre (scope, prim_name PGet, r), bounds u a), WAll (r, k (TVar r))))

(* ---- algorithm 1 (Vc/Wp.v, Logic/Wpf.v) ---- *)

let rec wmap f = function
  | WGoal (l, g) -> WGoal (l, f g)
  | WAnd (w1, w2) -> WAnd (wmap f w1, wmap f w2)
  | WImp (h, w) -> WImp (f h, wmap f w)
  | WAll (x, w) -> WAll (x, wmap f w)

let wsubst s w = wmap (fsubst s) w

(* [len a] replaced by [t], by the substitution of a node of lecture 9. *)
let wsubst_len a t w = wmap (L.fsub_node (L.L a) t) w
let rename t x y s = match t with TyArr -> add_arr x y s | _ -> add_int x (TVar y) s

let rec call_subst (delta : senv) r xs =
  match delta with
  | [] -> subst_empty
  | (y, t) :: delta' ->
      let s = rename t (old_name y) y (call_subst delta' r xs) in
      if memb y xs then rename t y (copy_name r y) s else s

let rec copy_subst (delta : senv) r xs =
  match delta with
  | [] -> subst_empty
  | (y, t) :: delta' -> if memb y xs then rename t y (copy_name r y) (copy_subst delta' r xs) else copy_subst delta' r xs

let unsupported scope what = WGoal (LPre (scope, what, ""), ffalse)
let entry_goal rs with_r inv lp = fconj (inv :: (if with_r then known_R rs lp else []))

let rec wp procs delta rs with_r scope c k =
  let go c k = wp procs delta rs with_r scope c k in
  match c with
  | CSkip -> k
  | CAssign (x, t) -> (
      match state_type delta x with
      | TyArr -> ( match t with WVar b -> wsubst (add_arr x b subst_empty) k | _ -> unsupported scope "array assignment")
      | _ -> wp_term scope t (fun u -> wsubst (add_int x u subst_empty) k))
  | CSet (a, i, t) ->
      wp_term scope i (fun u -> wp_term scope t (fun _ -> WAnd (WGoal (LPre (scope, prim_name PSet, a), bounds u a), k)))
  | CPop a ->
      WAnd
        ( WGoal (LPre (scope, prim_name PPop, a), FLt (TConst Z.zero, TLen a)),
          wsubst_len a (TSub (TLen a, TConst Z.one)) k )
  | CSeq (c1, c2) -> go c1 (go c2 k)
  | CIf (b, c1, c2) ->
      let p = wcond_formula b in
      WAnd (WImp (p, go c1 k), WImp (FNot p, go c2 k))
  | CWhile (r, lp, b, inv, body) ->
      let xs = wmods procs body in
      let s = copy_subst delta r xs in
      WAnd
        ( WGoal (LPre (scope, lp, r), entry_goal rs with_r inv lp),
          WAll (r, walls (List.map (copy_name r) xs) (WImp (fsubst s (fand inv (FNot (wcond_formula b))), wsubst s k))) )
  | CCall (r, p) -> (
      match find_proc p procs with
      | Some pr ->
          let xs = pr.pr_mod in
          WAnd
            ( WGoal (LPre (scope, p, r), fconj pr.pr_pre),
              WAll
                ( r,
                  walls (List.map (copy_name r) xs)
                    (WImp (fsubst (call_subst delta r xs) pr.pr_post, wsubst (copy_subst delta r xs) k)) ) )
      | None -> WGoal (LPre (scope, p, r), ffalse))

let body_hyps rs lp inv b = List.fold_left extend [] ((inv :: known_R rs lp) @ [ wcond_formula b ])

let rec loop_obligations procs delta rs with_r c =
  match c with
  | CWhile (_, lp, b, inv, body) ->
      flatten (body_hyps rs lp inv b) (wp procs delta rs with_r lp body (WGoal (LResult lp, inv)))
      @ loop_obligations procs delta rs with_r body
  | CSeq (c1, c2) | CIf (_, c1, c2) -> loop_obligations procs delta rs with_r c1 @ loop_obligations procs delta rs with_r c2
  | CSkip | CAssign _ | CSet _ | CPop _ | CCall _ -> []

(* ---- checking a program (Vc/Check.v) ---- *)

let triple_vcs w rs with_r scope phi c psi =
  flatten (List.fold_left extend [] phi) (wp w.w_procs w.w_delta rs with_r scope c (WGoal (LResult scope, psi)))
  @ loop_obligations w.w_procs w.w_delta rs with_r c

let triple_obligations_with with_r w = triple_vcs w (main_Rs w) with_r client_scope w.w_pre w.w_main w.w_post

let proc_obligations_with with_r w pr =
  triple_vcs w (proc_Rs w pr) with_r pr.pr_name (proc_pre w pr) pr.pr_body pr.pr_post

let procs_obligations_with with_r w = List.concat_map (proc_obligations_with with_r w) w.w_procs
let vc_obligations_with with_r w = procs_obligations_with with_r w @ triple_obligations_with with_r w
let triple_obligations w = triple_obligations_with true w
let procs_obligations w = procs_obligations_with true w
let vc_obligations w = vc_obligations_with true w

let trans_obligations w =
  let sp, p, cl = translate w in
  prog_obligations w.w_delta sp p @ client_obligations w.w_delta sp p cl

let vc_mods_ok w = List.for_all (fun pr -> subset (wmod w.w_procs pr.pr_body) pr.pr_mod) w.w_procs

let rec conds_pure = function
  | CIf (b, c1, c2) -> cond_pure b && conds_pure c1 && conds_pure c2
  | CWhile (_, _, b, _, body) -> cond_pure b && conds_pure body
  | CSeq (c1, c2) -> conds_pure c1 && conds_pure c2
  | CSkip | CAssign _ | CSet _ | CPop _ | CCall _ -> true

let prog_all f w = List.for_all (fun pr -> f pr.pr_body) w.w_procs && f w.w_main

(* The source table: names of user mode, distinct; the targets of call
   that are not in it. *)
let procs_named w =
  distinct (List.map (fun pr -> pr.pr_name) w.w_procs) && List.for_all (fun pr -> proc_ok MUser pr.pr_name) w.w_procs

let rec undeclared ps = function
  | CCall (_, p) -> if memb p ps then [] else [ p ]
  | CSeq (c1, c2) | CIf (_, c1, c2) -> undeclared ps c1 @ undeclared ps c2
  | CWhile (_, _, _, _, body) -> undeclared ps body
  | CSkip | CAssign _ | CSet _ | CPop _ -> []

let undeclared_calls w =
  let ps = List.map (fun pr -> pr.pr_name) w.w_procs in
  List.concat_map (fun pr -> undeclared ps pr.pr_body) w.w_procs @ undeclared ps w.w_main

(* The invariants in their source scopes: Δ, inside a procedure also
   [old.x]; a name [gh.y] of the translation is outside both. *)
let invs_scoped ctx c = List.for_all (formula_ok ctx) (invs c)

let prog_invs_scoped w =
  let delta = w.w_delta in
  List.for_all (fun pr -> invs_scoped (delta @ old_ctx delta) pr.pr_body) w.w_procs && invs_scoped delta w.w_main

let translation_ok w =
  let sp, p, cl = translate w in
  let* () = ty_prog MTrans w.w_delta sp p in
  let* _ = ty_client MTrans w.w_delta sp p cl in
  require (spec_ok w.w_delta sp p) "the contracts: scope or sorts"

(* The admissibility of a source program: the names of the table, the
   calls, the scopes of the invariants, conditions without reads, the
   translation. *)
let source_ok w =
  let* () = require (procs_named w) "function names" in
  let* () = match undeclared_calls w with [] -> Ok () | p :: _ -> Error ("unknown function " ^ p) in
  let* () = require (prog_invs_scoped w) "an invariant: scope or sorts" in
  let* () = require (prog_all conds_pure w) "a read in a condition" in
  translation_ok w

let program_ok w =
  let* () = source_ok w in
  require (vc_mods_ok w) "modifies"

let check_triple oracle w0 = judge oracle (triple_obligations (number w0))
let check_procs oracle w0 = judge oracle (procs_obligations (number w0))

let check_program oracle w0 =
  let w = number w0 in
  let* () = program_ok w in
  Ok (judge oracle (vc_obligations w))

(* Both algorithms side by side on one program. *)
type trace = {
  trace_prog : wprog;
  trace_spec : hspec;
  trace_procs : prog;
  trace_client : client;
  trace_wp : wpf;
  trace_index : wpf;
  trace_vcs : obligation list;
  trace_obs : obligation list;
}

let trace_of w0 =
  let w = number w0 in
  let sp, p, cl = translate w in
  { trace_prog = w; trace_spec = sp; trace_procs = p; trace_client = cl;
    trace_wp = wp w.w_procs w.w_delta (main_Rs w) true client_scope w.w_main (WGoal (LResult client_scope, w.w_post));
    trace_index = windex p sp w.w_delta client_scope [] [] cl.cl_body cl.cl_post;
    trace_vcs = vc_obligations w; trace_obs = trans_obligations w }

(* ---- the split of disequalities (Oracle/Neq.v) ---- *)

let is_neq = function FNot (FEq _) -> true | _ -> false
let alts = function FNot (FEq (t, u)) -> [ FLt (t, u); FLt (u, t) ] | h -> [ h ]

(* One element of every list, in every combination, the first varying
   slowest. *)
let rec choices = function
  | [] -> [ [] ]
  | xs :: l -> List.concat_map (fun x -> List.map (fun c -> x :: c) (choices l)) xs

let neq_parts ob =
  let hs = List.concat_map conjuncts ob.ob_hyps in
  if List.exists is_neq hs then List.map (fun hs' -> { ob with ob_hyps = hs' }) (choices (List.map alts hs)) else [ ob ]

let rec judge_all oracle = function
  | [] -> Proved []
  | ob :: obs -> (
      match oracle ob with
      | Proved c -> ( match judge_all oracle obs with Proved cs -> Proved (c :: cs) | Refuted m -> Refuted m | Unknown w -> Unknown w)
      | Refuted m -> Refuted m
      | Unknown w -> Unknown w)

let neq_oracle oracle ob = judge_all oracle (neq_parts ob)

(* ---- a table of lemmas (Oracle/Lemmas.v) ---- *)

(* An entry: a name and an obligation; the proof is Rocq's. *)
type lemma_entry = { lm_name : string; lm_ob : obligation }

(* The certificate of the inner oracle, or the name of a lemma. *)
type 'c lproof = Inner of 'c | Lemma of string

let lookup table ob = List.find_opt (fun e -> e.lm_ob = ob) table

let lemma_oracle table oracle ob =
  match oracle ob with
  | Proved c -> Proved (Inner c)
  | Refuted m -> Refuted m
  | Unknown why -> ( match lookup table ob with Some e -> Proved (Lemma e.lm_name) | None -> Unknown why)

(* ---- the heap variant: triples (Heap/Syntax.v) ---- *)

type htriple = { h_vars : string list; h_addrs : string list; h_pre : formula list; h_cmd : cmd; h_post : formula }

let hnumber h =
  let c, _ = num_cmd h.h_cmd { n_rd = 0; n_cl = 0; n_loop = 0 } in
  { h with h_cmd = c }

(* ---- its checker (Heap/Typing.v) ---- *)

let hnames h = h.h_vars @ h.h_addrs
let is_var h x = memb x h.h_vars
let is_addr h a = memb a h.h_addrs
let addr_ok h a = require (is_addr h a) ("not an address name: " ^ a)

let rec hterm_ok h = function
  | WVar x -> require (memb x (hnames h)) ("not a variable: " ^ x)
  | WNum _ -> Ok ()
  | WAdd (t1, t2) | WSub (t1, t2) ->
      let* () = hterm_ok h t1 in
      hterm_ok h t2
  | WLen a -> addr_ok h a
  | WGet (_, a, i) ->
      let* () = addr_ok h a in
      hterm_ok h i

let hcond_ok h b =
  let* () = require (cond_pure b) "a read in a condition" in
  match b with
  | WLt (t1, t2) | WLe (t1, t2) | WEq (t1, t2) ->
      let* () = hterm_ok h t1 in
      hterm_ok h t2

let rec hcmd_ok h = function
  | CSkip -> Ok ()
  | CAssign (x, t) ->
      let* () = require (not (is_addr h x)) ("an address name is immutable: " ^ x) in
      let* () = require (is_var h x) ("not a variable: " ^ x) in
      hterm_ok h t
  | CSet (a, i, t) ->
      let* () = addr_ok h a in
      let* () = hterm_ok h i in
      hterm_ok h t
  | CPop a -> addr_ok h a
  | CSeq (c1, c2) ->
      let* () = hcmd_ok h c1 in
      hcmd_ok h c2
  | CIf (b, c1, c2) ->
      let* () = hcond_ok h b in
      let* () = hcmd_ok h c1 in
      hcmd_ok h c2
  | CWhile _ -> Error "a loop in the heap variant"
  | CCall (_, p) -> Error ("a call in the heap variant: " ^ p)

let hformula_ok h p =
  kfree p && List.for_all (fun x -> memb x (hnames h)) (fvars p) && List.for_all (is_addr h) (flens p) && fbvars p = []

let ty_heap h =
  let* () = require (distinct (hnames h) && List.for_all var_ok (hnames h)) "variables and address names" in
  let* () = require (List.for_all (hformula_ok h) (h.h_post :: h.h_pre)) "the pre- and postcondition: scope or sorts" in
  hcmd_ok h h.h_cmd

(* ---- its evaluator (Heap/Eval.v, Lang/Store.v) ---- *)

type stuck = SBounds of Z.t list * Z.t * Z.t | SEmpty | SAbsent of string | SType of string
type heap = (Z.t * Z.t list) list
type hstate = { hs_vars : (string * Z.t) list; hs_heap : heap }
type hanswer = HDone of hstate | HStuck of stuck

let rec hlookup p (h : heap) = match h with [] -> None | (q, l) :: h' -> if Z.equal p q then Some l else hlookup p h'

let rec hupdate p l (h : heap) : heap =
  match h with [] -> [] | (q, l') :: h' -> if Z.equal p q then (q, l) :: h' else (q, l') :: hupdate p l h'

let hvar s x = match assoc x s.hs_vars with Some z -> Ok z | None -> Error (SAbsent x)

(* The address of [a] and the array there. *)
let harr s a =
  let* p = hvar s a in
  match hlookup p s.hs_heap with Some l -> Ok (p, l) | None -> Error (SAbsent a)

let zlen l = Z.of_int (List.length l)
let in_bounds l i = Z.leq Z.zero i && Z.lt i (zlen l)

let rec replace_nth l n v =
  match l with [] -> [] | x :: l' -> if n = 0 then v :: l' else x :: replace_nth l' (n - 1) v

let rec removelast = function [] | [ _ ] -> [] | x :: l -> x :: removelast l

let rec hterm s t =
  match t with
  | WVar x -> hvar s x
  | WNum z -> Ok z
  | WAdd (t1, t2) ->
      let* v1 = hterm s t1 in
      let* v2 = hterm s t2 in
      Ok (Z.add v1 v2)
  | WSub (t1, t2) ->
      let* v1 = hterm s t1 in
      let* v2 = hterm s t2 in
      Ok (Z.sub v1 v2)
  | WLen a ->
      let* _, l = harr s a in
      Ok (zlen l)
  | WGet (_, a, i) ->
      let* v = hterm s i in
      let* _, l = harr s a in
      if in_bounds l v then Ok (List.nth l (Z.to_int v)) else Error (SBounds (l, v, zlen l))

let hcond s b =
  let two op t1 t2 =
    let* v1 = hterm s t1 in
    let* v2 = hterm s t2 in
    Ok (op v1 v2)
  in
  match b with WLt (t1, t2) -> two Z.lt t1 t2 | WLe (t1, t2) -> two Z.leq t1 t2 | WEq (t1, t2) -> two Z.equal t1 t2

let set_heap s p l = { s with hs_heap = hupdate p l s.hs_heap }

let rec heval c s =
  match c with
  | CSkip -> Ok s
  | CAssign (x, t) -> (
      let* v = hterm s t in
      match assoc_update x v s.hs_vars with Some vs -> Ok { s with hs_vars = vs } | None -> Error (SAbsent x))
  | CSet (a, i, t) ->
      let* vi = hterm s i in
      let* v = hterm s t in
      let* p, l = harr s a in
      if in_bounds l vi then Ok (set_heap s p (replace_nth l (Z.to_int vi) v)) else Error (SBounds (l, vi, zlen l))
  | CPop a -> (
      let* p, l = harr s a in
      match l with [] -> Error SEmpty | _ -> Ok (set_heap s p (removelast l)))
  | CSeq (c1, c2) ->
      let* s1 = heval c1 s in
      heval c2 s1
  | CIf (b, c1, c2) ->
      let* v = hcond s b in
      if v then heval c1 s else heval c2 s
  | CWhile _ -> Error (SType "a loop in the heap variant")
  | CCall _ -> Error (SType "a call in the heap variant")

let hrun c s = match heval c s with Ok s' -> HDone s' | Error why -> HStuck why

let hadm h s =
  List.for_all (fun x -> Option.is_some (assoc x s.hs_vars)) (h.h_vars @ h.h_addrs)
  && List.for_all (fun a -> Result.is_ok (harr s a)) h.h_addrs

(* The valuation of a state: a name its integer, [len a] the length of
   the array at the address of [a], 0 without one; booleans false. *)
let hval s : L.valn =
  { L.vi = (fun x -> Option.value (assoc x s.hs_vars) ~default:Z.zero);
    vb = (fun _ -> false);
    vl = (fun a -> match harr s a with Ok (_, l) -> zlen l | Error _ -> Z.zero) }

(* A formula in that valuation, the unknowns false. *)
let hsat s p = L.fev (hval s) p

(* A state from a counter-model: every declared name its integer, at the
   address of every address name an array of zeros of its length, the
   first name at an address giving the length. *)
let state_of_cmodel h (m : cmodel) =
  let v = L.valn_of m in
  { hs_vars = List.map (fun x -> (x, v.L.vi x)) (h.h_vars @ h.h_addrs);
    hs_heap =
      List.fold_left
        (fun hp a ->
          match hlookup (v.L.vi a) hp with
          | Some _ -> hp
          | None -> hp @ [ (v.L.vi a, List.init (max 0 (Z.to_int (v.L.vl a))) (fun _ -> Z.zero)) ])
        [] h.h_addrs }

(* ---- the rule of pop (Heap/Wp.v) ---- *)

let rec wlens = function
  | WGoal (_, g) -> flens g
  | WAnd (w1, w2) -> wlens w1 @ wlens w2
  | WImp (h, w) -> flens h @ wlens w
  | WAll (_, w) -> wlens w

let rec fresh_names seen = function
  | [] -> []
  | x :: l -> if memb x seen then fresh_names seen l else x :: fresh_names (x :: seen) l

let aliases b k = fresh_names [ b ] (wlens k)
let shortened b = TSub (TLen b, TConst Z.one)

let rec pop_branches b aa k =
  match aa with
  | [] -> k
  | a :: aa' ->
      WAnd
        ( WImp (FLt (TVar a, TVar b), pop_branches b aa' k),
          WAnd
            ( WImp (FEq (TVar a, TVar b), WImp (FEq (TLen a, TLen b), pop_branches b aa' (wsubst_len a (shortened b) k))),
              WImp (FLt (TVar b, TVar a), pop_branches b aa' k) ) )

let pop_rule scope b k =
  WAnd
    ( WGoal (LPre (scope, prim_name PPop, b), FLt (TConst Z.zero, TLen b)),
      pop_branches b (aliases b k) (wsubst_len b (shortened b) k) )

let rec hwp scope c k =
  let go c k = hwp scope c k in
  match c with
  | CSkip -> k
  | CAssign (x, t) -> wp_term scope t (fun u -> wsubst (add_int x u subst_empty) k)
  | CSet (a, i, t) ->
      wp_term scope i (fun u -> wp_term scope t (fun _ -> WAnd (WGoal (LPre (scope, prim_name PSet, a), bounds u a), k)))
  | CPop b -> pop_rule scope b k
  | CSeq (c1, c2) -> go c1 (go c2 k)
  | CIf (b, c1, c2) ->
      let p = wcond_formula b in
      WAnd (WImp (p, go c1 k), WImp (FNot p, go c2 k))
  | CWhile (r, lp, _, _, _) -> WGoal (LPre (scope, lp, r), ffalse)
  | CCall (r, p) -> WGoal (LPre (scope, p, r), ffalse)

(* ---- its check (Heap/Check.v) ---- *)

let heap_obligations h =
  flatten (List.fold_left extend [] h.h_pre) (hwp client_scope h.h_cmd (WGoal (LResult client_scope, h.h_post)))

let check_heap oracle h0 =
  let h = hnumber h0 in
  let* () = ty_heap h in
  Ok (judge oracle (heap_obligations h))
