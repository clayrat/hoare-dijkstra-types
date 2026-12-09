(** * The translation of commands into ANF

    ⟦c⟧ₖ by the rules of the plan of the lecture, in continuation-passing
    style: [trTerm t n k] evaluates [t] into an atom and hands it to [k]
    with the next free number of a temporary; [tr c n k] runs [c] and
    then [k].  The names bound by [let] are [rd.N] for the result of a
    read and [cl.N] for the result of a call or a loop, both from the
    numbering pass, and [tmp.N] for the rest, from a counter of the
    translation restarted in every body.

      x                 let tmp = read x
      len a             let tmp = read a; let tmp′ = length(tmp)
      t₁ + t₂, t₁ − t₂  t₁; t₂; let tmp = add/sub(a₁, a₂)
      rd.N = a[t]       t; let tmp = read a; let rd.N = get(tmp, aₜ)
      x := t            t; write x aₜ
      a[i] := t         i; t; let tmp = read a; let tmp′ = set(tmp, aᵢ, aₜ);
                        write a tmp′
      pop a             let tmp = read a; let tmp′ = pop(tmp); write a tmp′
      c₁; c₂            ⟦c₁⟧ then ⟦c₂⟧
      if t₁ < t₂ …      t₁; t₂; if a₁ < a₂ then ⟦c₁⟧ₖ else ⟦c₂⟧ₖ
      call p            let cl.N = p()
      while b inv I do c, numbered cl.N and loop.j:
                        let cl.N = loop.j(; ḡ)

    A branch passes [k] into both branches, as [wp] passes the
    postcondition into them; the code of [k] is copied.  So n
    conditionals in sequence give 2ⁿ copies of the rest, and the
    translation and its check grow exponentially: [translation_ok]
    allocates 0.2, 3.1 and 49.5 MiB at n = 8, 12, 16.  A deliberate
    simplification for the programs of the lecture.  A shared
    continuation in ANF, supported by its checker, would make the
    translation linear, not the obligations: [wp] by substitution and
    the index give one set per path, 2ⁿ on both sides (65 536 at
    n = 16).

    The loop numbered j becomes the procedure [loop.j] without
    parameters, returning [()], with the body

      if b then ⟦c⟧; let cl.N = loop.j(; ḡ) in ret () else ret ()

    and the contract (G, {I ∧ R}, {I ∧ ¬b}, mod(c)), R from the pass
    Known of the enclosing triple.  The ghost parameters G (decision 9)
    are [gh.y] for every [old.y] free in I ∧ R of the loop or of a loop
    nested in it, in the order of Δ; in the contract [old.y] is written
    [gh.y]: inside [loop.j] the name [old.y] would mean the value on
    entry to the loop.  A loop passes [old.y] for [gh.y] where it stands
    in the body of a procedure, [gh.y] where it stands in the body of
    another loop; the recursive call passes its own [gh.y].  The main
    command has no [old]: there G is empty.  The names [old.y] and
    [gh.y] the translation relies on are checked before it, in
    [source_ok] of Vc/Check.v: an invariant mentions [old.y] only inside
    a procedure, and never [gh.y], which a ghost parameter would bind.

    A procedure of the table becomes a function of the same name without
    parameters, returning [()], with the same contract and [modifies];
    the main triple becomes the client.  The procedures of the loops of
    the procedures come after them, then those of the main command.  The
    result is checked by the checker of stage 1 in translation mode
    inside [check_program]. *)

From Stdlib Require Import String List ZArith.
Import ListNotations.
From Liquid.Logic Require Import Formula Subst.
From Liquid.Refine Require Import Env(fnames).
From Hoare.Lang Require Import Names Syntax.
From Hoare.HoareTy Require Import Spec.
From Hoare.While Require Import Syntax Mod Known.

Local Open Scope list_scope.

(** ** Ghost parameters of loops *)

(** I ∧ R of a loop and of every loop nested in it. *)
Fixpoint loop_facts (Rs : rtable) (c : cmd) : list formula :=
  match c with
  | CWhile _ lp _ inv body => inv :: known_R Rs lp ++ loop_facts Rs body
  | CSeq c1 c2 | CIf _ c1 c2 => loop_facts Rs c1 ++ loop_facts Rs c2
  | CSkip | CAssign _ _ | CSet _ _ _ | CPop _ | CCall _ _ => []
  end.

Definition uses_old (fs : list formula) (y : string) : bool :=
  existsb (fun f => memb (old_name y) (fnames f)) fs.

(** The state variables [y] whose [old.y] the loop [c] or a loop nested
    in it mentions, in the order of Δ. *)
Definition ghost_vars (Δ : senv) (Rs : rtable) (c : cmd) : senv :=
  filter (fun p => uses_old (loop_facts Rs c) (fst p)) Δ.

Definition ghost_params (gv : senv) : list (string * ty) := map (fun p => (gh_name (fst p), snd p)) gv.

(** [old.y ↦ gh.y]. *)
Definition old_to_gh (gv : senv) : subst :=
  fold_right (fun p s =>
    match snd p with
    | TyArr => add_arr (old_name (fst p)) (gh_name (fst p)) s
    | _ => add_int (old_name (fst p)) (TVar (gh_name (fst p))) s
    end) subst_empty gv.

(** The ghost arguments of a call of a loop: [gh.y] in the body of a
    loop, [old.y] in a procedure. *)
Definition ghost_args (inloop : bool) (gv : senv) : list garg :=
  map (fun p => if inloop then GGh (fst p) else GOld (fst p)) gv.

(** ** Terms, conditions, commands *)

Fixpoint trTerm (t : wterm) (n : nat) (k : atom -> nat -> expr) : expr :=
  match t with
  | WVar x => ERead (tmp_name n) x (k (AVar (tmp_name n)) (S n))
  | WNum z => k (ANum z) n
  | WAdd t1 t2 =>
      trTerm t1 n (fun a1 n1 => trTerm t2 n1 (fun a2 n2 =>
        EPrim (tmp_name n2) PAdd [a1; a2] (k (AVar (tmp_name n2)) (S n2))))
  | WSub t1 t2 =>
      trTerm t1 n (fun a1 n1 => trTerm t2 n1 (fun a2 n2 =>
        EPrim (tmp_name n2) PSub [a1; a2] (k (AVar (tmp_name n2)) (S n2))))
  | WLen a =>
      ERead (tmp_name n) a
        (EPrim (tmp_name (S n)) PLength [AVar (tmp_name n)] (k (AVar (tmp_name (S n))) (S (S n))))
  | WGet r a i =>
      trTerm i n (fun ai n1 =>
        ERead (tmp_name n1) a (EPrim r PGet [AVar (tmp_name n1); ai] (k (AVar r) (S n1))))
  end.

Definition trCond (b : wcond) (n : nat) (k : cond -> nat -> expr) : expr :=
  let two c t1 t2 := trTerm t1 n (fun a1 n1 => trTerm t2 n1 (fun a2 n2 => k (CCmp c a1 a2) n2)) in
  match b with
  | WLt t1 t2 => two CLt t1 t2
  | WLe t1 t2 => two CLe t1 t2
  | WEq t1 t2 => two CEq t1 t2
  end.

Section Tr.
  Variable Δ : senv.
  Variable Rs : rtable.
  (** In the body of a loop procedure. *)
  Variable inloop : bool.

  Fixpoint tr (c : cmd) (n : nat) (k : nat -> expr) : expr :=
    match c with
    | CSkip => k n
    | CAssign x t => trTerm t n (fun a n1 => EWrite x a (k n1))
    | CPop a =>
        ERead (tmp_name n) a
          (EPrim (tmp_name (S n)) PPop [AVar (tmp_name n)] (EWrite a (AVar (tmp_name (S n))) (k (S (S n)))))
    | CSet a i t =>
        trTerm i n (fun ai n1 => trTerm t n1 (fun av n2 =>
          ERead (tmp_name n2) a
            (EPrim (tmp_name (S n2)) PSet [AVar (tmp_name n2); ai; av]
               (EWrite a (AVar (tmp_name (S n2))) (k (S (S n2)))))))
    | CSeq c1 c2 => tr c1 n (fun n1 => tr c2 n1 k)
    | CIf b c1 c2 => trCond b n (fun cnd n1 => EIf cnd (tr c1 n1 k) (tr c2 n1 k))
    | CCall r p => ECall r p [] [] (k n)
    | CWhile r lp _ _ _ => ECall r lp [] (ghost_args inloop (ghost_vars Δ Rs c)) (k n)
    end.
End Tr.

(** ** Loop procedures *)

Section Loops.
  Variable procs : list wproc.
  Variable Δ : senv.
  Variable Rs : rtable.

  (** The contract and the body of the procedure of the loop
      [CWhile r lp b inv body], from the parts of the loop. *)
  Definition loop_contract (r lp : string) (b : wcond) (inv : formula) (body : cmd) : hcontract :=
    let gv := ghost_vars Δ Rs (CWhile r lp b inv body) in
    let s := old_to_gh gv in
    mkHC (ghost_params gv) (map (fsubst s) (inv :: known_R Rs lp))
         (fsubst s (fand inv (FNot (wcond_formula b)))) (wmods procs body).

  Definition loop_body (r lp : string) (b : wcond) (inv : formula) (body : cmd) : expr :=
    let gs := ghost_args true (ghost_vars Δ Rs (CWhile r lp b inv body)) in
    trCond b 0 (fun cnd n1 =>
      EIf cnd (tr Δ Rs true body n1 (fun _ => ECall r lp [] gs (ERet AUnit))) (ERet AUnit)).

  (** The procedures of the loops of [c], nested ones included, with their
      contracts. *)
  Fixpoint tr_loops (c : cmd) : list (fundef * (string * hcontract)) :=
    match c with
    | CWhile r lp b inv body =>
        (mkFun lp [] TyUnit (loop_body r lp b inv body), (lp, loop_contract r lp b inv body)) :: tr_loops body
    | CSeq c1 c2 | CIf _ c1 c2 => tr_loops c1 ++ tr_loops c2
    | CSkip | CAssign _ _ | CSet _ _ _ | CPop _ | CCall _ _ => []
    end.
End Loops.

(** ** Programs *)

Definition tr_contract (pr : wproc) : string * hcontract :=
  (pr_name pr, mkHC [] (pr_pre pr) (pr_post pr) (pr_mod pr)).

Definition tr_proc (W : wprog) (pr : wproc) : fundef :=
  mkFun (pr_name pr) [] TyUnit (tr (w_delta W) (proc_Rs W pr) false (pr_body pr) 0 (fun _ => ERet AUnit)).

Definition all_loops (W : wprog) : list (fundef * (string * hcontract)) :=
  flat_map (fun pr => tr_loops (w_procs W) (w_delta W) (proc_Rs W pr) (pr_body pr)) (w_procs W)
    ++ tr_loops (w_procs W) (w_delta W) (main_Rs W) (w_main W).

(** The contracts, the procedures and the client of a numbered program. *)
Definition translate (W : wprog) : hspec * prog * client :=
  let loops := all_loops W in
  (map tr_contract (w_procs W) ++ map snd loops,
   map (tr_proc W) (w_procs W) ++ map fst loops,
   mkClient (w_pre W) (tr (w_delta W) (main_Rs W) false (w_main W) 0 (fun _ => ERet AUnit)) (w_post W)).
