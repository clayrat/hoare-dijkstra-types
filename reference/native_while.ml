(* The native reference of lecture 10 (see native_std.ml): the WHILE
   commands, what a command changes, the pass Known and the numbering
   (While/, but Translate.v); the terms of algorithm 1 (Vc/Term.v),
   shared by algorithm 1 and the heap variant. *)

open Native_std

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
