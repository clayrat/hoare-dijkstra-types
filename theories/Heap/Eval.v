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
    one address has one length, and then the state is no model of it. *)

From Stdlib Require Import String List Bool ZArith.
Import ListNotations.
From Liquid.Common Require Import Assoc Result.
From Liquid.Logic Require Import Formula.
From Hoare.Lang Require Import Store(stuck(..), assoc_update).
From Hoare.Lang Require Import Eval(in_bounds, replace_nth).
From Hoare.While Require Import Syntax.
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
