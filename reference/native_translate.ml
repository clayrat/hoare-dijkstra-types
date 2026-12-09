(* The native reference of lecture 10 (see native_std.ml): the
   translation of WHILE programs into ANF with the procedures of loops
   (While/Translate.v). *)

open Native_std
open Native_anf
open Native_while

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

let ghost_args inloop (gv : senv) = List.map (fun (y, _) -> if inloop then GGh y else GOld y) gv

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

(* The contract and the body of the procedure of the loop
   CWhile (r, lp, b, inv, body), from the parts of the loop. *)
let loop_contract procs delta rs r lp b inv body =
  let gv = ghost_vars delta rs (CWhile (r, lp, b, inv, body)) in
  let s = old_to_gh gv in
  { hc_ghost = ghost_params gv;
    hc_pre = List.map (fsubst s) (inv :: known_R rs lp);
    hc_post = fsubst s (fand inv (FNot (wcond_formula b)));
    hc_mod = wmods procs body }

let loop_body delta rs r lp b inv body =
  let gs = ghost_args true (ghost_vars delta rs (CWhile (r, lp, b, inv, body))) in
  tr_cond b 0 (fun cnd n1 -> EIf (cnd, tr delta rs true body n1 (fun _ -> ECall (r, lp, [], gs, ERet AUnit)), ERet AUnit))

let rec tr_loops procs delta rs c =
  match c with
  | CWhile (r, lp, b, inv, body) ->
      ( { fd_name = lp; fd_params = []; fd_ret = TyUnit; fd_body = loop_body delta rs r lp b inv body },
        (lp, loop_contract procs delta rs r lp b inv body) )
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
