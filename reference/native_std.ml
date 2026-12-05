(* The native reference of lecture 10, written by hand in seven files,
   with the exact integers of Zarith:

   - native_std.ml, this file: what is taken from the native reference
     of lecture 9 and the helpers shared by the others; the formulas of
     wp of all three generators; the context Δ of the state variables
     and the primitives, shared by both languages; the names of
     lecture 10 and their forms;
   - native_anf.ml: the language with a state, its checker in both modes,
     the Hoare contracts and algorithm 2 (the generator with the current
     names μ, its index, the checks of programs and clients);
   - native_while.ml: the WHILE commands, what a command changes, the
     pass Known, the numbering and the terms of algorithm 1;
   - native_translate.ml: the translation into ANF with the procedures
     of loops, the first file that needs both languages;
   - native_vc.ml: algorithm 1 (wp and the checks of programs);
   - native_oracle.ml: the oracles over an oracle (the split of
     disequalities, a table of lemmas), on this file only;
   - native_heap.ml: the heap variant (its checker, evaluator, rule of
     pop and check), on this file and native_while.ml.

   It does not see the extract.  The logic and the solver are those of
   the native reference of lecture 9 (Liquid_native, compiled from the
   submodule as it is).  Everything else follows the files of Rocq, one
   section each, definition for definition, with the same order of the
   outputs and the same error strings, so that the two can be read side
   by side; diff.ml compares them on the examples, through the module [N]
   of bridge.ml, which includes the seven files in this order.

   Not here: the inference of invariants (Infer/), the evaluator of the
   ANF language (Lang/Eval.v), the proofs. *)

module L = Liquid_native

(* ---- lecture 9: types, logic, solver, helpers (Liquid_native) ---- *)

(* Three kinds of names, each under its name in Rocq:
   - the types of lecture 9, re-exported with their constructors, so that
     values pass to Liquid_native unchanged;
   - functions of Liquid_native: the constructors of formulas, [fsubst],
     [formula_ok], [extend], [emit], the solver [prove], [falsifies],
     results, [distinct];
   - definitions of the Rocq modules written again here: the names of a
     formula, [judge] for any oracle, [assoc].
   A verdict carries the certificate of its oracle, [unit] for [prove]. *)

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

(* A hypothesis added at the end of a list, [true] dropped (Refine/Spec.v). *)
let extend = L.extend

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
let ( let* ) = L.( let* )
let require = L.require
let mapM = L.mapM

let assoc x l = List.assoc_opt x l
let has x l = List.mem_assoc x l

let distinct = L.distinct

(* ---- the formulas of wp (Refine/Wp.v of lecture 9, Logic/Wpf.v) ---- *)

(* The nested formula of the three generators: the index of algorithm 2,
   wp of algorithm 1 and of the heap variant.  The native reference of
   lecture 9 has none: [wpf] and [flatten] are written again here. *)
type wpf = WGoal of label * formula | WAnd of wpf * wpf | WImp of formula * wpf | WAll of string * wpf

let emit = L.emit

let rec flatten h = function
  | WGoal (l, g) -> emit l h g
  | WAnd (w1, w2) -> flatten h w1 @ flatten h w2
  | WImp (p, w) -> flatten (extend h p) w
  | WAll (_, w) -> flatten h w

let rec walls xs w = match xs with [] -> w | x :: xs' -> WAll (x, walls xs' w)

let rec wmap f = function
  | WGoal (l, g) -> WGoal (l, f g)
  | WAnd (w1, w2) -> WAnd (wmap f w1, wmap f w2)
  | WImp (h, w) -> WImp (f h, wmap f w)
  | WAll (x, w) -> WAll (x, wmap f w)

let wsubst s w = wmap (fsubst s) w

(* [len a] replaced by [t], by the substitution of a node of lecture 9. *)
let wsubst_len a t w = wmap (L.fsub_node (L.L a) t) w

(* ---- the state variables and the primitives (Lang/Syntax.v, Lang/Store.v) ---- *)

(* The typing context Δ of the state variables, of WHILE and of ANF. *)
type senv = (string * ty) list

let state_type (delta : senv) y = match assoc y delta with Some t -> t | None -> TyUnit

(* The primitives: the operations of ANF, the reads, writes and pop of
   WHILE; their names label the obligations of all three generators. *)
type prim = PAdd | PSub | PLength | PGet | PSet | PPop

let prim_name = function
  | PAdd -> "+" | PSub -> "-" | PLength -> "length" | PGet -> "get" | PSet -> "set" | PPop -> "pop"

(* The first binding of [x] updated; [None] when there is none. *)
let rec assoc_update x v m =
  match m with
  | [] -> None
  | (y, w) :: m' -> (
      if x = y then Some ((y, v) :: m')
      else match assoc_update x v m' with Some m'' -> Some ((y, w) :: m'') | None -> None)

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
