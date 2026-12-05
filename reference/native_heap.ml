(* The native reference of lecture 10 (see native_std.ml): the heap
   variant (Heap/), over the WHILE commands and the terms of algorithm 1,
   without procedures and loops; it sees neither algorithm.

   The variant is the bridge to lecture 11.  In the main line an array
   is a value, and pop b cannot change a.  Here names hold addresses, so
   two names may denote one array: the rule of pop splits on a < b,
   a = b and b < a, and n := len a; pop b; x := a[n − 1] is accepted
   only with a ≠ b in the precondition, refuted on the branch a = b
   otherwise.  Every assertion has to know which names are equal, and a
   contract has to speak of all of the heap: the frame problem, which
   separation logic and its frame rule solve in lecture 11.  Here it is
   demonstration 2 (Examples/Pop.v) and exercise 11 of the plan. *)

open Native_std
open Native_while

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
