(* The native reference of lecture 10 (see native_std.ml): algorithm 1
   (Vc/, but Term.v), after the translation, which its checks of
   programs use. *)

open Native_std
open Native_anf
open Native_while
open Native_translate

(* ---- algorithm 1 (Vc/Wp.v) ---- *)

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
