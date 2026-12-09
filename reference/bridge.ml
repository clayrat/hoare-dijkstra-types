(* The bridge from the extract to the native reference: the values of
   the extract translated into the native syntax, constructor by
   constructor — formulas, obligations, labels, the counter-models and
   the states of the heap in both directions, the WHILE programs, the
   programs with a state, contracts and clients, triples of the heap.
   The integers need no translation: the big integers of the extract
   are Zarith's; the numbers of the names of the native reference are
   OCaml integers.  The examples are in examples.ml. *)

open Hoare

(* The native reference, its files as one module. *)
module N = struct
  include Native_std
  include Native_anf
  include Native_while
  include Native_translate
  include Native_vc
  include Native_oracle
  include Native_heap
end

(* ---- the logic ---- *)

let rec n_term = function
  | TVar x -> N.TVar x
  | TConst z -> N.TConst z
  | TAdd (a, b) -> N.TAdd (n_term a, n_term b)
  | TSub (a, b) -> N.TSub (n_term a, n_term b)
  | TMul (k, t) -> N.TMul (k, n_term t)
  | TLen a -> N.TLen a

let n_batom = function BVar x -> N.BVar x | BConst c -> N.BConst c
let n_arg = function UInt t -> N.UInt (n_term t) | UBool b -> N.UBool (n_batom b)

let rec n_formula = function
  | FLe (a, b) -> N.FLe (n_term a, n_term b)
  | FLt (a, b) -> N.FLt (n_term a, n_term b)
  | FEq (a, b) -> N.FEq (n_term a, n_term b)
  | FAtom b -> N.FAtom (n_batom b)
  | FKappa (k, us) -> N.FKappa (k, List.map n_arg us)
  | FAnd (p, q) -> N.FAnd (n_formula p, n_formula q)
  | FOr (p, q) -> N.FOr (n_formula p, n_formula q)
  | FNot p -> N.FNot (n_formula p)

let n_formulas = List.map n_formula

let n_label = function
  | LResult s -> N.LResult s
  | LPre (s, f, x) -> N.LPre (s, f, x)
  | LMeasureNonneg f -> N.LMeasureNonneg f
  | LMeasureDecr (f, x) -> N.LMeasureDecr (f, x)

let n_obligation (ob : obligation) : N.obligation =
  { N.ob_label = n_label ob.ob_label; ob_hyps = n_formulas ob.ob_hyps; ob_goal = n_formula ob.ob_goal }

let n_obligations = List.map n_obligation
let n_cmodel (m : cmodel) : N.cmodel = { N.cm_int = m.cm_int; cm_bool = m.cm_bool; cm_len = m.cm_len }
let x_cmodel (m : N.cmodel) : cmodel = { cm_int = m.N.cm_int; cm_bool = m.N.cm_bool; cm_len = m.N.cm_len }

let rec n_wpf = function
  | WGoal (l, g) -> N.WGoal (n_label l, n_formula g)
  | WAnd (w1, w2) -> N.WAnd (n_wpf w1, n_wpf w2)
  | WImp (h, w) -> N.WImp (n_formula h, n_wpf w)
  | WAll (x, w) -> N.WAll (x, n_wpf w)

(* ---- names ---- *)

let n_kind = function
  | KPlain -> N.KPlain
  | KRd n -> N.KRd n
  | KCl n -> N.KCl n
  | KTmp n -> N.KTmp n
  | KLoop n -> N.KLoop n
  | KCopy (r, y) -> N.KCopy (r, y)
  | KOld y -> N.KOld y
  | KGh y -> N.KGh y
  | KOther -> N.KOther

let n_mode = function MUser -> N.MUser | MTrans -> N.MTrans

(* ---- programs with a state ---- *)

let n_ty = function TyInt -> N.TyInt | TyBool -> N.TyBool | TyUnit -> N.TyUnit | TyArr -> N.TyArr | TyList -> N.TyList
let n_atom = function AVar x -> N.AVar x | ANum z -> N.ANum z | ABool b -> N.ABool b | AUnit -> N.AUnit
let n_cmp = function CLt -> N.CLt | CLe -> N.CLe | CEq -> N.CEq
let n_cond = function CAtom a -> N.CAtom (n_atom a) | CCmp (c, a, b) -> N.CCmp (n_cmp c, n_atom a, n_atom b)
let n_prim = function PAdd -> N.PAdd | PSub -> N.PSub | PLength -> N.PLength | PGet -> N.PGet | PSet -> N.PSet | PPop -> N.PPop

let n_garg = function GOld y -> N.GOld y | GGh y -> N.GGh y

let rec n_expr = function
  | ERet a -> N.ERet (n_atom a)
  | EPrim (x, p, args, e) -> N.EPrim (x, n_prim p, List.map n_atom args, n_expr e)
  | ECall (x, f, args, gs, e) -> N.ECall (x, f, List.map n_atom args, List.map n_garg gs, n_expr e)
  | ERead (x, y, e) -> N.ERead (x, y, n_expr e)
  | EWrite (y, a, e) -> N.EWrite (y, n_atom a, n_expr e)
  | EIf (c, e1, e2) -> N.EIf (n_cond c, n_expr e1, n_expr e2)

let n_tenv g = List.map (fun (x, t) -> (x, n_ty t)) g

let n_fundef (fd : fundef) : N.fundef =
  { N.fd_name = fd.fd_name; fd_params = n_tenv fd.fd_params; fd_ret = n_ty fd.fd_ret; fd_body = n_expr fd.fd_body }

let n_prog p = List.map n_fundef p

let n_hcontract (c : hcontract) : N.hcontract =
  { N.hc_ghost = n_tenv c.hc_ghost; hc_pre = n_formulas c.hc_pre; hc_post = n_formula c.hc_post; hc_mod = c.hc_mod }

let n_hspec sp = List.map (fun (f, c) -> (f, n_hcontract c)) sp
let n_client (cl : client) : N.client = { N.cl_pre = n_formulas cl.cl_pre; cl_body = n_expr cl.cl_body; cl_post = n_formula cl.cl_post }
let n_cur mu = List.map (fun (y, a) -> (y, n_atom a)) mu

(* ---- WHILE programs ---- *)

let rec n_wterm = function
  | WVar x -> N.WVar x
  | WNum z -> N.WNum z
  | WAdd (a, b) -> N.WAdd (n_wterm a, n_wterm b)
  | WSub (a, b) -> N.WSub (n_wterm a, n_wterm b)
  | WLen a -> N.WLen a
  | WGet (r, a, i) -> N.WGet (r, a, n_wterm i)

let n_wcond = function
  | WLt (a, b) -> N.WLt (n_wterm a, n_wterm b)
  | WLe (a, b) -> N.WLe (n_wterm a, n_wterm b)
  | WEq (a, b) -> N.WEq (n_wterm a, n_wterm b)

let rec n_cmd = function
  | CSkip -> N.CSkip
  | CAssign (x, t) -> N.CAssign (x, n_wterm t)
  | CSet (a, i, t) -> N.CSet (a, n_wterm i, n_wterm t)
  | CPop a -> N.CPop a
  | CSeq (c1, c2) -> N.CSeq (n_cmd c1, n_cmd c2)
  | CIf (b, c1, c2) -> N.CIf (n_wcond b, n_cmd c1, n_cmd c2)
  | CWhile (r, lp, b, inv, c) -> N.CWhile (r, lp, n_wcond b, n_formula inv, n_cmd c)
  | CCall (r, p) -> N.CCall (r, p)

let n_wproc (pr : wproc) : N.wproc =
  { N.pr_name = pr.pr_name; pr_pre = n_formulas pr.pr_pre; pr_post = n_formula pr.pr_post; pr_mod = pr.pr_mod;
    pr_body = n_cmd pr.pr_body }

let n_wprog (w : wprog) : N.wprog =
  { N.w_delta = n_tenv w.w_delta; w_procs = List.map n_wproc w.w_procs; w_pre = n_formulas w.w_pre; w_main = n_cmd w.w_main;
    w_post = n_formula w.w_post }

let n_rtable (rs : rtable) = List.map (fun (lp, r) -> (lp, n_formulas r)) rs
let n_translate (((sp, p), cl) : (hspec * prog) * client) = (n_hspec sp, n_prog p, n_client cl)

let n_trace (t : trace) : N.trace =
  { N.trace_prog = n_wprog t.trace_prog; trace_spec = n_hspec t.trace_spec; trace_procs = n_prog t.trace_procs;
    trace_client = n_client t.trace_client; trace_wp = n_wpf t.trace_wp; trace_index = n_wpf t.trace_index;
    trace_vcs = n_obligations t.trace_vcs; trace_obs = n_obligations t.trace_obs }

(* ---- the table of lemmas ---- *)

let n_lemma (e : lemma_entry) : N.lemma_entry = { N.lm_name = e.lm_name; lm_ob = n_obligation e.lm_ob }
let n_table t = List.map n_lemma t

(* ---- the heap ---- *)

let n_htriple (h : htriple) : N.htriple =
  { N.h_vars = h.h_vars; h_addrs = h.h_addrs; h_pre = n_formulas h.h_pre; h_cmd = n_cmd h.h_cmd; h_post = n_formula h.h_post }

let n_stuck = function
  | SBounds (l, i, n) -> N.SBounds (l, i, n)
  | SEmpty -> N.SEmpty
  | SAbsent x -> N.SAbsent x
  | SType w -> N.SType w

let n_hstate (s : hstate) : N.hstate = { N.hs_vars = s.hs_vars; hs_heap = s.hs_heap }
let x_hstate (s : N.hstate) : hstate = { hs_vars = s.N.hs_vars; hs_heap = s.N.hs_heap }
let n_hanswer = function HDone s -> N.HDone (n_hstate s) | HStuck why -> N.HStuck (n_stuck why)
