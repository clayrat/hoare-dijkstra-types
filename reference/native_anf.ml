(* The native reference of lecture 10 (see native_std.ml): the language
   with a state (Lang/), the Hoare contracts and algorithm 2 (HoareTy/). *)

open Native_std

(* ---- the language with a state (Lang/Syntax.v) ---- *)

(* A ghost argument: [old.y] of the calling procedure, or [gh.y], a
   ghost parameter of the calling procedure of a loop. *)
type garg = GOld of string | GGh of string

type expr =
  | ERet of atom
  | EPrim of string * prim * atom list * expr
  | ECall of string * string * atom list * garg list * expr  (* let x = f(args; ghosts) in e *)
  | ERead of string * string * expr
  | EWrite of string * atom * expr
  | EIf of cond * expr * expr

type fundef = { fd_name : string; fd_params : (string * ty) list; fd_ret : ty; fd_body : expr }
type prog = fundef list

let find_fun f (p : prog) = List.find_opt (fun fd -> fd.fd_name = f) p

let state_ty = function TyInt | TyArr -> true | TyBool | TyUnit | TyList -> false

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
let ghost_arg_ty (delta : senv) inproc gh = function
  | GOld y -> if inproc then assoc y delta else None
  | GGh y -> assoc (gh_name y) gh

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


let rec bind_state (delta : senv) name img s =
  match delta with [] -> s | (y, t) :: delta' -> bind_atom (name y) t (img y) (bind_state delta' name img s)

let ghost_atom = function GOld y -> AVar y | GGh y -> AVar (gh_name y)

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

(* ---- the index (HoareTy/Index.v) ---- *)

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
