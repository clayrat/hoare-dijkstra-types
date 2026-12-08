(** * The evaluator of the heap variant

    Commands with a heap run directly, without ANF (decisions 2 and 8).
    There are no calls and no loops, so there is no fuel: the answer is
    the final state or [Stuck] with a reason of Lang/Store.v.  A state is
    the integers of the variables and the address names, and the heap, a
    finite map from addresses to arrays.

    - [a[t]] reads the array at the address of [a]; out of bounds it is
      [SBounds], as [get]; [a[i] := t] writes there, with the same check.
    - [pop a] drops the last element of the array at the address of [a],
      [SEmpty] on an empty one.  Every name at that address sees it.
    - An absent name, or an address name whose address holds no array,
      is [SAbsent]; a loop or a call, which the checker rejects, [SType].

    A state is admissible for a triple ([hadm]) when every declared name
    has a value and the address of every address name holds an array.
    It gives a valuation of the logic ([hval]): a name its integer,
    [len a] the length of the array at the address of [a].  Two names at
    one address have one length, a fact the logic sees only in the rule
    of [pop].

    [state_of_cmodel] makes a state from a counter-model, for the run of
    demonstration 2 (plan, stage 9): every declared name its integer, and
    at the address of every address name an array of zeros of its
    length.  When two names share an address, the first one gives the
    length: a counter-model may give them two, the logic not knowing that
    one address has one length, and then the state is no model of it.

    [heval_num]: a command and its numbering (While/Number.v) have one
    run; the evaluator does not read the names of the reads. *)

From Stdlib Require Import String List Bool ZArith.
Import ListNotations.
From Liquid.Common Require Import Assoc Result.
From Liquid.Logic Require Import Formula.
From Hoare.Lang Require Import Store(stuck(..), assoc_update).
From Hoare.Lang Require Import Eval(in_bounds, replace_nth).
From Hoare.While Require Import Syntax Number.
From Hoare.Heap Require Import Syntax.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition heap : Type := list (Z * list Z).

Record hstate : Type := mkHState {
  hs_vars : list (string * Z);
  hs_heap : heap
}.

Inductive hanswer : Type :=
| HDone (s : hstate)
| HStuck (why : stuck).

(** ** The heap *)

Fixpoint hlookup (p : Z) (h : heap) : option (list Z) :=
  match h with
  | [] => None
  | (q, l) :: h' => if Z.eqb p q then Some l else hlookup p h'
  end.

Fixpoint hupdate (p : Z) (l : list Z) (h : heap) : heap :=
  match h with
  | [] => []
  | (q, l') :: h' => if Z.eqb p q then (q, l) :: h' else (q, l') :: hupdate p l h'
  end.

Definition hvar (s : hstate) (x : string) : result stuck Z :=
  match assoc x (hs_vars s) with Some z => Ok z | None => Err (SAbsent x) end.

(** The address of [a] and the array there. *)
Definition harr (s : hstate) (a : string) : result stuck (Z * list Z) :=
  let* p := hvar s a in
  match hlookup p (hs_heap s) with Some l => Ok (p, l) | None => Err (SAbsent a) end.

Definition zlen (l : list Z) : Z := Z.of_nat (length l).

(** ** Terms, conditions, commands *)

Fixpoint hterm (s : hstate) (t : wterm) : result stuck Z :=
  match t with
  | WVar x => hvar s x
  | WNum z => Ok z
  | WAdd t1 t2 => let* v1 := hterm s t1 in let* v2 := hterm s t2 in Ok (v1 + v2)
  | WSub t1 t2 => let* v1 := hterm s t1 in let* v2 := hterm s t2 in Ok (v1 - v2)
  | WLen a => let* pl := harr s a in Ok (zlen (snd pl))
  | WGet _ a i =>
      let* v := hterm s i in
      let* pl := harr s a in
      let l := snd pl in
      if in_bounds l v then Ok (nth (Z.to_nat v) l 0) else Err (SBounds l v (zlen l))
  end.

Definition hcond (s : hstate) (b : wcond) : result stuck bool :=
  match b with
  | WLt t1 t2 => let* v1 := hterm s t1 in let* v2 := hterm s t2 in Ok (v1 <? v2)
  | WLe t1 t2 => let* v1 := hterm s t1 in let* v2 := hterm s t2 in Ok (v1 <=? v2)
  | WEq t1 t2 => let* v1 := hterm s t1 in let* v2 := hterm s t2 in Ok (v1 =? v2)
  end.

Definition set_heap (s : hstate) (p : Z) (l : list Z) : hstate :=
  mkHState (hs_vars s) (hupdate p l (hs_heap s)).

Fixpoint heval (c : cmd) (s : hstate) : result stuck hstate :=
  match c with
  | CSkip => Ok s
  | CAssign x t =>
      let* v := hterm s t in
      match assoc_update x v (hs_vars s) with
      | Some vs => Ok (mkHState vs (hs_heap s))
      | None => Err (SAbsent x)
      end
  | CSet a i t =>
      let* vi := hterm s i in
      let* v := hterm s t in
      let* pl := harr s a in
      let '(p, l) := pl in
      if in_bounds l vi then Ok (set_heap s p (replace_nth l (Z.to_nat vi) v))
      else Err (SBounds l vi (zlen l))
  | CPop a =>
      let* pl := harr s a in
      let '(p, l) := pl in
      match l with [] => Err SEmpty | _ => Ok (set_heap s p (removelast l)) end
  | CSeq c1 c2 => let* s1 := heval c1 s in heval c2 s1
  | CIf b c1 c2 => let* v := hcond s b in if v then heval c1 s else heval c2 s
  | CWhile _ _ _ _ _ => Err (SType "a loop in the heap variant")
  | CCall _ _ => Err (SType "a call in the heap variant")
  end.

Definition hrun (c : cmd) (s : hstate) : hanswer :=
  match heval c s with Ok s' => HDone s' | Err why => HStuck why end.

(** ** States and the logic *)

Definition hadm (H : htriple) (s : hstate) : bool :=
  forallb (fun x => match assoc x (hs_vars s) with Some _ => true | None => false end) (app (h_vars H) (h_addrs H))
  && forallb (fun a => match harr s a with Ok _ => true | Err _ => false end) (h_addrs H).

Definition hval (s : hstate) : valuation :=
  mkVal (fun x => match assoc x (hs_vars s) with Some z => z | None => 0 end)
        (fun _ => false)
        (fun a => match harr s a with Ok pl => zlen (snd pl) | Err _ => 0 end).

Definition hsat (s : hstate) (p : formula) : Prop := holds no_kappa (hval s) p.

(** A state from a counter-model. *)
Definition state_of_cmodel (H : htriple) (m : cmodel) : hstate :=
  let ρ := val_of_cmodel m in
  mkHState (map (fun x => (x, vint ρ x)) (app (h_vars H) (h_addrs H)))
    (fold_left (fun h a =>
        match hlookup (vint ρ a) h with
        | Some _ => h
        | None => app h [(vint ρ a, repeat 0 (Z.to_nat (vlen ρ a)))]
        end) (h_addrs H) []).

(** ** The heap after a write *)

Lemma hlookup_hupdate : forall p l h q,
  hlookup q (hupdate p l h) =
  if Z.eqb q p then match hlookup p h with Some _ => Some l | None => None end else hlookup q h.
Proof.
  intros p l h q. induction h as [|[r l'] h IH]; cbn [hupdate hlookup].
  - destruct (Z.eqb q p); reflexivity.
  - destruct (Z.eqb_spec p r) as [-> | Hpr]; cbn [hlookup].
    + destruct (Z.eqb_spec q r); reflexivity.
    + rewrite IH. destruct (Z.eqb_spec q r) as [-> | Hqr]; [ | reflexivity].
      destruct (Z.eqb_spec r p); [congruence | reflexivity].
Qed.

Lemma hlookup_set_at : forall s p l l', hlookup p (hs_heap s) = Some l ->
  hlookup p (hs_heap (set_heap s p l')) = Some l'.
Proof. intros s p l l' E. cbn [set_heap hs_heap]. now rewrite hlookup_hupdate, Z.eqb_refl, E. Qed.

Lemma hlookup_set_other : forall s p l' q, q <> p ->
  hlookup q (hs_heap (set_heap s p l')) = hlookup q (hs_heap s).
Proof.
  intros s p l' q Hne. cbn [set_heap hs_heap]. rewrite hlookup_hupdate.
  destruct (Z.eqb_spec q p); [contradiction | reflexivity].
Qed.

(** ** The numbered command runs alike *)

Lemma hterm_num : forall s t n t' n', num_term t n = (t', n') -> hterm s t' = hterm s t.
Proof.
  intros s. induction t as [x | z | t1 IH1 t2 IH2 | t1 IH1 t2 IH2 | a | r a i IH]; intros n t' n' E;
    cbn [num_term] in E.
  - injection E as <- _. reflexivity.
  - injection E as <- _. reflexivity.
  - destruct (num_term t1 n) as [t1' n1] eqn:E1. destruct (num_term t2 n1) as [t2' n2] eqn:E2.
    injection E as <- _. cbn [hterm]. now rewrite (IH1 _ _ _ E1), (IH2 _ _ _ E2).
  - destruct (num_term t1 n) as [t1' n1] eqn:E1. destruct (num_term t2 n1) as [t2' n2] eqn:E2.
    injection E as <- _. cbn [hterm]. now rewrite (IH1 _ _ _ E1), (IH2 _ _ _ E2).
  - injection E as <- _. reflexivity.
  - destruct (num_term i n) as [i' n1] eqn:E1. injection E as <- _. cbn [hterm]. now rewrite (IH _ _ _ E1).
Qed.

Lemma hcond_num : forall s b n b' n', num_cond b n = (b', n') -> hcond s b' = hcond s b.
Proof.
  intros s b n b' n' E.
  destruct b as [t1 t2 | t1 t2 | t1 t2]; cbn [num_cond] in E;
    destruct (num_term t1 n) as [t1' n1] eqn:E1; destruct (num_term t2 n1) as [t2' n2] eqn:E2;
    injection E as <- _; cbn [hcond]; now rewrite (hterm_num s _ _ _ _ E1), (hterm_num s _ _ _ _ E2).
Qed.

Lemma heval_num : forall c k c' k' s, num_cmd c k = (c', k') -> heval c' s = heval c s.
Proof.
  induction c as [ | x t | a i t | b | c1 IH1 c2 IH2 | b c1 IH1 c2 IH2 | r lp b inv body IH | r p];
    intros k c' k' s E; cbn [num_cmd] in E.
  - injection E as <- _. reflexivity.
  - destruct (num_term t (n_rd k)) as [t' n] eqn:Et. injection E as <- _. cbn [heval].
    now rewrite (hterm_num s _ _ _ _ Et).
  - destruct (num_term i (n_rd k)) as [i' n1] eqn:Ei. destruct (num_term t n1) as [t' n2] eqn:Et.
    injection E as <- _. cbn [heval]. now rewrite (hterm_num s _ _ _ _ Ei), (hterm_num s _ _ _ _ Et).
  - injection E as <- _. reflexivity.
  - destruct (num_cmd c1 k) as [c1' k1] eqn:E1. destruct (num_cmd c2 k1) as [c2' k2] eqn:E2.
    injection E as <- _. cbn [heval]. rewrite (IH1 _ _ _ s E1).
    destruct (heval c1 s) as [s1 | e]; cbn [bind]; [exact (IH2 _ _ _ s1 E2) | reflexivity].
  - destruct (num_cond b (n_rd k)) as [b' n] eqn:Eb. destruct (num_cmd c1 (with_rd k n)) as [c1' k1] eqn:E1.
    destruct (num_cmd c2 k1) as [c2' k2] eqn:E2. injection E as <- _. cbn [heval].
    rewrite (hcond_num s _ _ _ _ Eb).
    destruct (hcond s b) as [[] | e]; cbn [bind]; [exact (IH1 _ _ _ s E1) | exact (IH2 _ _ _ s E2) | reflexivity].
  - cbv zeta in E. destruct (num_cond b (n_rd k)) as [b' n] eqn:Eb.
    destruct (num_cmd body (mkCnt n (S (n_cl k)) (S (n_loop k)))) as [body' k1] eqn:E1.
    injection E as <- _. reflexivity.
  - injection E as <- _. reflexivity.
Qed.
