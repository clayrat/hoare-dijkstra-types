(** * Names: the plain names of programs and the reserved forms

    Programs, procedures, parameters and state variables are named by
    plain names: nonempty and without a dot.  Every name with a dot
    belongs to the generators and the translation (plan, stage 0):

    - [rd.N]   the result of the array read numbered N;
    - [cl.N]   the result of the call or the loop numbered N;
    - [tmp.N]  another temporary of the translation;
    - [loop.j] the procedure of the loop numbered j;
    - [r.y]    the copy of the state variable y after the call or the
               loop whose result is bound to [r];
    - [old.y]  the value of y on entry, in a postcondition;
    - [gh.y]   a ghost parameter of a loop procedure: the value of y on
               entry to the enclosing procedure.

    N and j are printed in decimal ([decimal]); y is a plain name that is
    not all digits ([var_name]).  The names [old], [gh] and [ν] are
    reserved: nothing binds them, so [old.y] and [gh.y] are never
    copies, and [ν] is the result in a postcondition.

    [classify] reads the form of a name back, splitting at its last dot.
    Its round trips on every form are the two lemmas the plan asks for
    instead of [reserved_copy] and [copy_inj] of lecture 9: the split at
    the last dot is unique ([split_last_app]), and the forms are pairwise
    disjoint, since a name has one [classify] ([classify_forms]).  The
    checker of stage 1 binds by [let_ok] and names procedures by
    [proc_ok], in one of two modes; [let_not_generated] says that no
    name it accepts is a copy, an [old.y] or a [gh.y]. *)

From Stdlib Require Import String Ascii List Bool Arith DecimalString DecimalNat.
Import ListNotations.
From Liquid.Lang Require Import Typing(has_dot, nu).

Local Open Scope string_scope.

(** ** Plain names and the split at the last dot *)

Definition plain (s : string) : bool :=
  match s with EmptyString => false | _ => negb (has_dot s) end.

Fixpoint split_last (s : string) : option (string * string) :=
  match s with
  | EmptyString => None
  | String c s' =>
      match split_last s' with
      | Some (p, y) => Some (String c p, y)
      | None => if Ascii.eqb c "." then Some (EmptyString, s') else None
      end
  end.

Lemma has_dot_app : forall s t, has_dot (s ++ t) = has_dot s || has_dot t.
Proof.
  induction s as [|c s IH]; intros t; cbn; [reflexivity|].
  rewrite IH, orb_assoc. reflexivity.
Qed.

Lemma split_last_none : forall s, has_dot s = false -> split_last s = None.
Proof.
  induction s as [|c s IH]; intros H; cbn in *; [reflexivity|].
  apply orb_false_iff in H as [Hc Hs]. rewrite IH, Hc by exact Hs. reflexivity.
Qed.

(** The split at the last dot is unique. *)
Lemma split_last_app : forall p y, has_dot y = false ->
  split_last (p ++ "." ++ y) = Some (p, y).
Proof.
  induction p as [|c p IH]; intros y Hy.
  - cbn. rewrite split_last_none by exact Hy. reflexivity.
  - specialize (IH y Hy). cbn in IH |- *. rewrite IH. reflexivity.
Qed.

Definition dotted (p y : string) : string := p ++ "." ++ y.

Lemma has_dot_dotted : forall p y, has_dot (dotted p y) = true.
Proof.
  intros p y. unfold dotted. rewrite has_dot_app. cbn. apply orb_true_r.
Qed.

Lemma plain_dotted : forall p y, plain (dotted p y) = false.
Proof.
  intros p y. pose proof (has_dot_dotted p y) as H. unfold plain.
  destruct (dotted p y); [discriminate | rewrite H; reflexivity].
Qed.

Lemma plain_has_dot : forall s, plain s = true -> has_dot s = false.
Proof.
  intros [|c s] H; cbn in *; [discriminate|]. now apply negb_true_iff in H.
Qed.

Lemma nu_plain : plain nu = true.
Proof. reflexivity. Qed.

(** ** Numbers in decimal *)

Definition decimal (n : nat) : string := NilZero.string_of_uint (Nat.to_uint n).

Definition decimal_of (s : string) : option nat :=
  match NilZero.uint_of_string s with Some d => Some (Nat.of_uint d) | None => None end.

Definition is_decimal (s : string) : bool :=
  match NilZero.uint_of_string s with Some _ => true | None => false end.

Lemma to_uint_not_nil : forall n, Nat.to_uint n <> Decimal.Nil.
Proof.
  intros n H. pose proof (DecimalNat.Unsigned.of_to n) as E.
  rewrite H in E. cbn in E. subst n. discriminate H.
Qed.

Lemma decimal_of_decimal : forall n, decimal_of (decimal n) = Some n.
Proof.
  intros n. unfold decimal_of, decimal.
  rewrite NilZero.usu by apply to_uint_not_nil.
  f_equal. apply DecimalNat.Unsigned.of_to.
Qed.

Lemma decimal_of_none : forall s, is_decimal s = false -> decimal_of s = None.
Proof. intros s. unfold is_decimal, decimal_of. destruct (NilZero.uint_of_string s); easy. Qed.

Lemma decimal_inj : forall n m, decimal n = decimal m -> n = m.
Proof.
  intros n m E. pose proof (decimal_of_decimal n) as Hn. rewrite E, decimal_of_decimal in Hn.
  injection Hn as ->. reflexivity.
Qed.

Lemma has_dot_digits : forall d, has_dot (NilEmpty.string_of_uint d) = false.
Proof. induction d; cbn; auto. Qed.

Lemma has_dot_decimal : forall n, has_dot (decimal n) = false.
Proof.
  intros n. unfold decimal, NilZero.string_of_uint.
  destruct (Nat.to_uint n); [reflexivity | apply has_dot_digits ..].
Qed.

(** ** Reserved and well-formed names *)

Definition reserved (x : string) : bool :=
  String.eqb x "old" || String.eqb x "gh" || String.eqb x nu.

(** A parameter, a state variable, the [y] of a copy: plain, not all
    digits. *)
Definition var_name (y : string) : bool := plain y && negb (is_decimal y).

Definition numbered (pre s : string) : bool :=
  match split_last s with
  | Some (p, n) => String.eqb p pre && is_decimal n
  | None => false
  end.

(** The names a call result is bound to: a plain name of the program,
    or [cl.N] of the translation. *)
Definition copy_base (r : string) : bool :=
  (plain r && negb (reserved r)) || numbered "cl" r.

Definition rd_name (n : nat) : string := dotted "rd" (decimal n).
Definition cl_name (n : nat) : string := dotted "cl" (decimal n).
Definition tmp_name (n : nat) : string := dotted "tmp" (decimal n).
Definition loop_name (j : nat) : string := dotted "loop" (decimal j).
Definition copy_name (r y : string) : string := dotted r y.
Definition old_name (y : string) : string := dotted "old" y.
Definition gh_name (y : string) : string := dotted "gh" y.

(** ** Classification *)

Inductive kind : Type :=
| KPlain
| KRd (n : nat)
| KCl (n : nat)
| KTmp (n : nat)
| KLoop (j : nat)
| KCopy (r y : string)
| KOld (y : string)
| KGh (y : string)
| KOther.

Definition classify (s : string) : kind :=
  if plain s then KPlain else
  match split_last s with
  | Some (p, y) =>
      match decimal_of y with
      | Some n =>
          if String.eqb p "rd" then KRd n
          else if String.eqb p "cl" then KCl n
          else if String.eqb p "tmp" then KTmp n
          else if String.eqb p "loop" then KLoop n
          else KOther
      | None =>
          if negb (plain y) then KOther
          else if String.eqb p "old" then KOld y
          else if String.eqb p "gh" then KGh y
          else if copy_base p then KCopy p y
          else KOther
      end
  | None => KOther
  end.

Lemma classify_plain : forall x, plain x = true -> classify x = KPlain.
Proof. intros x H. unfold classify. rewrite H. reflexivity. Qed.

Lemma classify_numbered : forall p n,
  classify (dotted p (decimal n)) =
    if String.eqb p "rd" then KRd n
    else if String.eqb p "cl" then KCl n
    else if String.eqb p "tmp" then KTmp n
    else if String.eqb p "loop" then KLoop n
    else KOther.
Proof.
  intros p n. unfold classify. rewrite plain_dotted. unfold dotted.
  rewrite split_last_app by apply has_dot_decimal. rewrite decimal_of_decimal. reflexivity.
Qed.

Lemma classify_rd : forall n, classify (rd_name n) = KRd n.
Proof. intros n. apply classify_numbered. Qed.

Lemma rd_name_inj : forall i j, rd_name i = rd_name j -> i = j.
Proof. intros i j E. pose proof (classify_rd i) as Hi. rewrite E, classify_rd in Hi. congruence. Qed.

Lemma classify_cl : forall n, classify (cl_name n) = KCl n.
Proof. intros n. apply classify_numbered. Qed.

Lemma classify_tmp : forall n, classify (tmp_name n) = KTmp n.
Proof. intros n. apply classify_numbered. Qed.

Lemma tmp_name_inj : forall i j, tmp_name i = tmp_name j -> i = j.
Proof.
  intros i j E. apply (f_equal classify) in E. rewrite !classify_tmp in E. now injection E.
Qed.

Lemma classify_loop : forall j, classify (loop_name j) = KLoop j.
Proof. intros j. apply classify_numbered. Qed.

Lemma classify_var : forall p y, var_name y = true ->
  classify (dotted p y) =
    if String.eqb p "old" then KOld y
    else if String.eqb p "gh" then KGh y
    else if copy_base p then KCopy p y
    else KOther.
Proof.
  intros p y Hy. unfold var_name in Hy. apply andb_true_iff in Hy as [Hp Hn].
  apply negb_true_iff in Hn.
  unfold classify. rewrite plain_dotted. unfold dotted.
  rewrite split_last_app by (apply plain_has_dot; exact Hp).
  rewrite decimal_of_none by exact Hn. rewrite Hp. reflexivity.
Qed.

Lemma classify_old : forall y, var_name y = true -> classify (old_name y) = KOld y.
Proof. intros y Hy. unfold old_name. rewrite classify_var by exact Hy. reflexivity. Qed.

Lemma old_name_inj : forall y1 y2, old_name y1 = old_name y2 -> y1 = y2.
Proof. intros y1 y2 H. unfold old_name, dotted in H. cbn in H. now injection H. Qed.

Lemma old_not_plain : forall y, plain (old_name y) = false.
Proof. intros y. unfold old_name. apply plain_dotted. Qed.

Lemma old_not_nu : forall y, old_name y <> nu.
Proof. intros y E. pose proof (old_not_plain y) as H. rewrite E in H. discriminate H. Qed.

Lemma classify_gh : forall y, var_name y = true -> classify (gh_name y) = KGh y.
Proof. intros y Hy. unfold gh_name. rewrite classify_var by exact Hy. reflexivity. Qed.

Lemma gh_name_inj : forall y1 y2, gh_name y1 = gh_name y2 -> y1 = y2.
Proof. intros y1 y2 H. unfold gh_name, dotted in H. cbn in H. now injection H. Qed.

Lemma gh_not_old : forall y y', gh_name y <> old_name y'.
Proof. intros y y' E. unfold gh_name, old_name, dotted in E. cbn in E. discriminate E. Qed.

Lemma gh_not_plain : forall y, plain (gh_name y) = false.
Proof. intros y. apply plain_dotted. Qed.

Lemma copy_base_not_reserved : forall r, copy_base r = true ->
  String.eqb r "old" = false /\ String.eqb r "gh" = false.
Proof.
  intros r H. unfold copy_base in H. apply orb_true_iff in H as [H|H].
  - apply andb_true_iff in H as [_ H]. apply negb_true_iff in H. unfold reserved in H.
    apply orb_false_iff in H as [H _]. apply orb_false_iff in H as [H1 H2]. auto.
  - unfold numbered in H.
    split; apply String.eqb_neq; intros ->; discriminate H.
Qed.

Lemma classify_copy : forall r y, copy_base r = true -> var_name y = true ->
  classify (copy_name r y) = KCopy r y.
Proof.
  intros r y Hr Hy. unfold copy_name. rewrite classify_var by exact Hy.
  destruct (copy_base_not_reserved r Hr) as [H1 H2]. rewrite H1, H2, Hr. reflexivity.
Qed.

(** Every form is read back by [classify]; since [classify] is a
    function and the constructors of [kind] differ, the forms are
    pairwise disjoint, and each is injective in its parts. *)
Lemma classify_forms : forall n r y, copy_base r = true -> var_name y = true ->
  classify (rd_name n) = KRd n /\ classify (cl_name n) = KCl n /\
  classify (tmp_name n) = KTmp n /\ classify (loop_name n) = KLoop n /\
  classify (copy_name r y) = KCopy r y /\ classify (old_name y) = KOld y /\
  classify (gh_name y) = KGh y.
Proof.
  intros n r y Hr Hy.
  repeat split; auto using classify_rd, classify_cl, classify_tmp, classify_loop,
    classify_copy, classify_old, classify_gh.
Qed.

Lemma copy_name_inj : forall r1 r2 y1 y2,
  copy_base r1 = true -> copy_base r2 = true -> var_name y1 = true -> var_name y2 = true ->
  copy_name r1 y1 = copy_name r2 y2 -> r1 = r2 /\ y1 = y2.
Proof.
  intros r1 r2 y1 y2 H1 H2 Hy1 Hy2 E.
  apply (f_equal classify) in E. rewrite !classify_copy in E by assumption.
  injection E as -> ->. split; reflexivity.
Qed.

Lemma append_inj_r : forall p s t, (p ++ s = p ++ t)%string -> s = t.
Proof. induction p as [|c p IH]; intros s t H; cbn in H; [exact H | injection H as H; exact (IH s t H)]. Qed.

Lemma copy_name_inj_r : forall r y1 y2, copy_name r y1 = copy_name r y2 -> y1 = y2.
Proof.
  intros r y1 y2 H. unfold copy_name, dotted in H. apply append_inj_r in H. cbn in H. now injection H.
Qed.

(** ** What may be bound, in the two modes of the checker *)

(** User mode checks programs built by hand and the variables of WHILE
    commands; translation mode checks the output of the translation. *)
Inductive mode : Type := MUser | MTrans.

Definition trans_only (m : mode) : bool := match m with MTrans => true | MUser => false end.

Definition let_ok (m : mode) (x : string) : bool :=
  match classify x with
  | KPlain => negb (reserved x)
  | KRd _ | KCl _ | KTmp _ => trans_only m
  | _ => false
  end.

Definition proc_ok (m : mode) (f : string) : bool :=
  match classify f with
  | KPlain => negb (reserved f)
  | KLoop _ => trans_only m
  | _ => false
  end.

(** Parameters, state variables and the variables of clients. *)
Definition var_ok (y : string) : bool := var_name y && negb (reserved y).

Lemma let_not_generated : forall m x r y,
  let_ok m x = true -> copy_base r = true -> var_name y = true ->
  x <> copy_name r y /\ x <> old_name y /\ x <> gh_name y.
Proof.
  intros m x r y Hx Hr Hy.
  repeat split; intros ->; unfold let_ok in Hx;
    [rewrite classify_copy in Hx by assumption
    | rewrite classify_old in Hx by assumption
    | rewrite classify_gh in Hx by assumption]; discriminate Hx.
Qed.

Lemma reserved_not_bound : forall m x, reserved x = true -> let_ok m x = false /\ var_ok x = false.
Proof.
  intros m x H. unfold let_ok, var_ok. rewrite H, andb_false_r. split; [|reflexivity].
  destruct (plain x) eqn:Hp.
  - rewrite classify_plain by exact Hp. reflexivity.
  - unfold reserved in H. repeat (apply orb_true_iff in H as [H|H]);
      apply String.eqb_eq in H; subst x; discriminate Hp.
Qed.

(** The name of a read is no variable. *)
Lemma rd_not_var : forall n, var_ok (rd_name n) = false.
Proof. intros n. unfold var_ok, var_name, rd_name. now rewrite plain_dotted. Qed.
