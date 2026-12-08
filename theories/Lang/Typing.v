(** * Base types, state variables and names

    The checker of lecture 9 with the typing context Δ of the state
    variables (plan, stage 1).  Besides the types it enforces the
    conventions that the generators rely on:

    - the three namespaces are disjoint: state variables (Δ),
      parameters, and the names bound by [let]; a state variable is no
      atom and is reached only by [read] and [write];
    - Δ declares distinct plain names of integers and arrays
      ([delta_ok]); parameters are plain, distinct, not reserved and not
      state variables;
    - every name bound by [let] is fresh: not bound before in its scope,
      not a state variable, and allowed by the mode ([let_ok] of
      Lang/Names.v); the checker trusts neither the numbering pass nor
      the counter of the translation;
    - the result of a call is named by a base of copies ([copy_base]):
      a plain name or [cl.N], so that the copies [r.y] of the generator
      (stage 2) have one of the forms of stage 0;
    - a call carries ghost arguments of the number and types of the
      ghost parameters of the callee: [old.y] for a state variable [y],
      only inside a procedure, or a ghost parameter [gh.y] of the caller
      itself; in user mode no contract has ghost parameters, so every
      list of ghost arguments is empty;
    - a function is named by [proc_ok]: [loop.j] only in translation
      mode; the names of the functions are distinct;
    - the pre- and postcondition of a client are scoped over Δ.

    Comparisons in a condition are between integers only, as in
    lecture 9. *)

From Stdlib Require Import String Ascii List Bool ZArith.
Import ListNotations.
From Liquid.Common Require Import Result Assoc.
From Liquid.Logic Require Import Formula.
From Liquid.Lang Require Import Typing(tenv, atom_ty, atoms_ty, tys_eqb, args_ok, cond_ok,
  distinct, ty_eqb_eq, ty_eqb_refl, tys_eqb_eq, args_ok_atoms_ty, distinct_NoDup, NoDup_map_inj).
From Liquid.Refine Require Import Spec(scope_of).
From Hoare.Lang Require Import Names Syntax Store.
From Hoare.HoareTy Require Import Spec.

Local Open Scope string_scope.

Definition prim_sig (p : prim) : list ty * ty :=
  match p with
  | PAdd | PSub => ([TyInt; TyInt], TyInt)
  | PLength => ([TyArr], TyInt)
  | PGet => ([TyArr; TyInt], TyInt)
  | PSet => ([TyArr; TyInt; TyInt], TyArr)
  | PPop => ([TyArr], TyArr)
  end.

Definition fresh_ok (m : mode) (Δ : senv) (Γ : tenv) (x : string) : bool :=
  let_ok m x && negb (has x Γ) && negb (has x Δ).

Definition ghosts_of (Sp : hspec) (f : string) : list (string * ty) := hc_ghost (hcontract_of Sp f).

(** The type of a ghost argument: [old.y] of the enclosing procedure,
    or one of the caller's own ghost parameters [gh.y]. *)
Definition ghost_arg_ty (Δ : senv) (inproc : bool) (G : list (string * ty)) (g : string) : option ty :=
  match classify g with
  | KOld y => if inproc then assoc y Δ else None
  | KGh _ => assoc g G
  | _ => None
  end.

Fixpoint ghost_args_ok (Δ : senv) (inproc : bool) (G : list (string * ty))
  (gs : list string) (H : list (string * ty)) : bool :=
  match gs, H with
  | [], [] => true
  | g :: gs', (_, T) :: H' =>
      match ghost_arg_ty Δ inproc G g with Some U => ty_eqb U T | None => false end
      && ghost_args_ok Δ inproc G gs' H'
  | _, _ => false
  end.

Section Check.
  Variable m : mode.
  Variable P : prog.
  Variable Sp : hspec.
  Variable Δ : senv.
  (** Inside a procedure (not a client), with its ghost parameters. *)
  Variable inproc : bool.
  Variable G : list (string * ty).

  Fixpoint ty_expr (Γ : tenv) (e : expr) : result string ty :=
    match e with
    | ERet a =>
        match atom_ty Γ a with
        | Some T => Ok T
        | None => Err "unbound variable"
        end
    | EPrim x p args e' =>
        let* _ := require (args_ok Γ args (fst (prim_sig p))) ("arguments of " ++ prim_name p) in
        let* _ := require (fresh_ok m Δ Γ x) ("name not fresh: " ++ x) in
        ty_expr ((x, snd (prim_sig p)) :: Γ) e'
    | ECall x f args gs e' =>
        match find_fun f P with
        | None => Err ("unknown function " ++ f)
        | Some fd =>
            let* _ := require (args_ok Γ args (map snd (fd_params fd))) ("arguments of " ++ f) in
            let* _ := require (ghost_args_ok Δ inproc G gs (ghosts_of Sp f)) ("ghost arguments of " ++ f) in
            let* _ := require (fresh_ok m Δ Γ x) ("name not fresh: " ++ x) in
            let* _ := require (copy_base x) ("result of a call, not a base of copies: " ++ x) in
            ty_expr ((x, fd_ret fd) :: Γ) e'
        end
    | ERead x y e' =>
        match assoc y Δ with
        | None => Err ("not a state variable: " ++ y)
        | Some T =>
            let* _ := require (fresh_ok m Δ Γ x) ("name not fresh: " ++ x) in
            ty_expr ((x, T) :: Γ) e'
        end
    | EWrite y a e' =>
        match assoc y Δ with
        | None => Err ("not a state variable: " ++ y)
        | Some T =>
            let* _ := require (args_ok Γ [a] [T]) ("value written to " ++ y) in
            ty_expr Γ e'
        end
    | EIf c e1 e2 =>
        let* _ := require (cond_ok Γ c) "condition" in
        let* T1 := ty_expr Γ e1 in
        let* T2 := ty_expr Γ e2 in
        let* _ := require (ty_eqb T1 T2) "branches of different types" in
        Ok T1
    end.
End Check.

(** Lists are left out of lecture 10. *)
Definition param_ty (T : ty) : bool := match T with TyList => false | _ => true end.

Definition delta_ok (Δ : senv) : bool :=
  distinct (map fst Δ) && forallb (fun p => var_ok (fst p) && state_ty (snd p)) Δ.

(** The ghost parameters of a contract: distinct names [gh.y] of the
    type of a state variable [y]. *)
Definition ghosts_ok (Δ : senv) (G : list (string * ty)) : bool :=
  distinct (map fst G) &&
  forallb (fun g => match classify (fst g) with
                    | KGh y => match assoc y Δ with Some T => ty_eqb T (snd g) | None => false end
                    | _ => false
                    end) G.

Definition params_ok (Δ : senv) (ps : list (string * ty)) : bool :=
  distinct (map fst ps) && forallb (fun p => var_ok (fst p) && negb (has (fst p) Δ) && param_ty (snd p)) ps.

Definition ty_fun (m : mode) (P : prog) (Sp : hspec) (Δ : senv) (fd : fundef) : result string unit :=
  let G := ghosts_of Sp (fd_name fd) in
  let* _ := require (params_ok Δ (fd_params fd)) ("parameters of " ++ fd_name fd) in
  let* _ := require (param_ty (fd_ret fd)) ("result type of " ++ fd_name fd) in
  let* _ := require (ghosts_ok Δ G) ("ghost parameters of " ++ fd_name fd) in
  let* T := ty_expr m P Sp Δ true G (fd_params fd) (fd_body fd) in
  require (ty_eqb T (fd_ret fd)) ("result of " ++ fd_name fd).

Definition no_ghosts (m : mode) (Sp : hspec) (P : prog) : bool :=
  match m with
  | MUser => forallb (fun fd => match ghosts_of Sp (fd_name fd) with [] => true | _ => false end) P
  | MTrans => true
  end.

Definition ty_prog (m : mode) (Δ : senv) (Sp : hspec) (P : prog) : result string unit :=
  let* _ := require (delta_ok Δ) "state variables" in
  let* _ := require (distinct (map fd_name P)) "function names" in
  let* _ := require (forallb (fun fd => proc_ok m (fd_name fd)) P) "function names" in
  let* _ := require (no_ghosts m Sp P) "ghost parameters in user mode" in
  let* _ := mapM (ty_fun m P Sp Δ) P in
  Ok tt.

Definition client_scoped (Δ : senv) (cl : client) : bool :=
  forallb (formula_ok [] (scope_of Δ)) (cl_pre cl) && formula_ok [] (scope_of Δ) (cl_post cl).

Definition ty_client (m : mode) (Δ : senv) (Sp : hspec) (P : prog) (cl : client) : result string ty :=
  let* _ := require (client_scoped Δ cl) "scope of the client" in
  ty_expr m P Sp Δ false [] [] (cl_body cl).

(** The checkers of the interfaces of Contracts.v. *)
Definition typed_prog (m : mode) (Δ : senv) (Sp : hspec) (P : prog) : bool := is_ok (ty_prog m Δ Sp P).

Definition typed_client (m : mode) (Δ : senv) (Sp : hspec) (P : prog) (cl : client) : bool :=
  is_ok (ty_client m Δ Sp P cl).

(** ** Inversion *)

Lemma find_fun_in : forall f P fd, find_fun f P = Some fd -> In fd P.
Proof.
  intros f P. induction P as [|d P IH]; cbn; intros fd H; [discriminate H | ].
  destruct (String.eqb f (fd_name d)); [injection H as <-; now left | right; auto].
Qed.

Lemma find_fun_name : forall f P fd, find_fun f P = Some fd -> fd_name fd = f.
Proof.
  intros f P. induction P as [|d P IH]; cbn; intros fd H; [discriminate H | ].
  destruct (String.eqb_spec f (fd_name d)) as [-> | _]; [injection H as <-; reflexivity | exact (IH fd H)].
Qed.

Lemma find_fun_self : forall P fd, NoDup (map fd_name P) -> In fd P -> find_fun (fd_name fd) P = Some fd.
Proof.
  intros P fd Hnd Hin. induction P as [|d P IH]; [destruct Hin | ].
  inversion Hnd as [|? ? Hn Hnd']; subst. cbn.
  destruct (String.eqb_spec (fd_name fd) (fd_name d)) as [E | Hne].
  - f_equal. destruct Hin as [<- | Hin]; [reflexivity | ]. exfalso. apply Hn. rewrite <- E. apply in_map, Hin.
  - destruct Hin as [<- | Hin]; [contradiction | exact (IH Hnd' Hin)].
Qed.

Lemma typed_prog_ok : forall m Δ Sp P, typed_prog m Δ Sp P = true -> ty_prog m Δ Sp P = Ok tt.
Proof.
  intros m Δ Sp P H. unfold typed_prog in H. apply is_ok_iff in H as [[] E]. exact E.
Qed.

Lemma ty_prog_parts : forall m Δ Sp P, ty_prog m Δ Sp P = Ok tt ->
  delta_ok Δ = true /\ NoDup (map fd_name P) /\ forall fd, In fd P -> ty_fun m P Sp Δ fd = Ok tt.
Proof.
  intros m Δ Sp P H. unfold ty_prog in H.
  bind_in H u1 H1. bind_in H u2 H2. bind_in H u3 H3. bind_in H u4 H4. bind_in H us Hus.
  apply require_ok in H1, H2. split; [exact H1 | split; [exact (distinct_NoDup _ H2) | ]].
  apply mapM_ok in Hus. intros fd Hin.
  assert (Hgen : forall l us', Forall2 (fun a b => ty_fun m P Sp Δ a = Ok b) l us' -> In fd l ->
                  ty_fun m P Sp Δ fd = Ok tt).
  { intros l us' Hl. induction Hl as [|d u l' us'' Hd _ IH]; intros Hi; [destruct Hi | ].
    destruct Hi as [<- | Hi]; [destruct u; exact Hd | auto]. }
  exact (Hgen P us Hus Hin).
Qed.

Lemma ty_fun_body : forall m P Sp Δ fd, ty_fun m P Sp Δ fd = Ok tt ->
  ty_expr m P Sp Δ true (ghosts_of Sp (fd_name fd)) (fd_params fd) (fd_body fd) = Ok (fd_ret fd).
Proof.
  intros m P Sp Δ fd H. unfold ty_fun in H.
  bind_in H u1 H1. bind_in H u2 H2. bind_in H u3 H3. bind_in H T HT.
  apply require_ok, ty_eqb_eq in H. subst T. exact HT.
Qed.

Lemma delta_ok_nodup : forall Δ, delta_ok Δ = true -> NoDup (map fst Δ).
Proof.
  intros Δ H. unfold delta_ok in H. apply andb_prop in H as [H _]. exact (distinct_NoDup _ H).
Qed.

(** Under distinct names, a declared type is the one [assoc] finds. *)
Lemma nodup_in_assoc : forall {A} (l : list (string * A)) x a,
  NoDup (map fst l) -> In (x, a) l -> assoc x l = Some a.
Proof.
  intros A l x a. induction l as [|[y b] l IH]; intros Hnd Hin; [destruct Hin|].
  inversion Hnd as [|? ? Hn Hnd']; subst. cbn.
  destruct Hin as [E | Hin].
  - injection E as -> ->. rewrite String.eqb_refl. reflexivity.
  - destruct (String.eqb_spec x y) as [-> | Hne]; [|exact (IH Hnd' Hin)].
    exfalso. apply Hn. change y with (fst (y, a)). apply in_map, Hin.
Qed.

(** The state variables: a pair of Δ is the one [assoc] finds, and its
    type is an integer or an array. *)
Section Delta.
  Variable Δ : senv.
  Hypothesis HΔ : delta_ok Δ = true.

  Lemma delta_assoc : forall y U, In (y, U) Δ -> assoc y Δ = Some U.
  Proof. intros y U H. exact (nodup_in_assoc Δ y U (delta_ok_nodup Δ HΔ) H). Qed.

  Lemma delta_ty : forall y U, assoc y Δ = Some U -> U = TyInt \/ U = TyArr.
  Proof.
    intros y U H. apply assoc_some_In in H. pose proof HΔ as H0. unfold delta_ok in H0.
    apply andb_prop in H0 as [_ Hf]. rewrite forallb_forall in Hf. specialize (Hf _ H).
    apply andb_prop in Hf as [_ Hs]. cbn [snd] in Hs. destruct U; try discriminate Hs; auto.
  Qed.
End Delta.

Lemma fresh_ok_inv : forall m Δ Γ x, fresh_ok m Δ Γ x = true ->
  let_ok m x = true /\ assoc x Γ = None /\ assoc x Δ = None.
Proof.
  intros m Δ Γ x H. unfold fresh_ok in H.
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply negb_true_iff, has_false in H2, H3. auto.
Qed.
