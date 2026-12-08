(** * The numbering pass

    Fills the name slots of a program (decision 10): every read [a[t]]
    gets the result [rd.N], every call and every loop the result [cl.N],
    every loop the procedure [loop.j].  The three counters run over the
    whole program, the procedures of the table first, then the main
    command, so a number names one node of the program.  Inside a read
    its index is numbered first; a call or a loop takes its numbers
    before its parts.  Whatever the slots held before is overwritten.

    Algorithm 1 binds these names in [wp], and the translation binds the
    same names by [let]: the result of a read is one name in both, and
    the copies [cl.N.y] after a call are named alike (plan, stage 5). *)

From Stdlib Require Import String List Lia.
Import ListNotations.
From Hoare.Lang Require Import Names.
From Hoare.While Require Import Syntax.

Record counters : Type := mkCnt { n_rd : nat; n_cl : nat; n_loop : nat }.

Definition with_rd (k : counters) (n : nat) : counters := mkCnt n (n_cl k) (n_loop k).

Fixpoint num_term (t : wterm) (n : nat) : wterm * nat :=
  match t with
  | WVar _ | WNum _ | WLen _ => (t, n)
  | WAdd t1 t2 =>
      let '(t1', n1) := num_term t1 n in
      let '(t2', n2) := num_term t2 n1 in
      (WAdd t1' t2', n2)
  | WSub t1 t2 =>
      let '(t1', n1) := num_term t1 n in
      let '(t2', n2) := num_term t2 n1 in
      (WSub t1' t2', n2)
  | WGet _ a i =>
      let '(i', n1) := num_term i n in
      (WGet (rd_name n1) a i', S n1)
  end.

Definition num_cond (b : wcond) (n : nat) : wcond * nat :=
  match b with
  | WLt t1 t2 => let '(t1', n1) := num_term t1 n in let '(t2', n2) := num_term t2 n1 in (WLt t1' t2', n2)
  | WLe t1 t2 => let '(t1', n1) := num_term t1 n in let '(t2', n2) := num_term t2 n1 in (WLe t1' t2', n2)
  | WEq t1 t2 => let '(t1', n1) := num_term t1 n in let '(t2', n2) := num_term t2 n1 in (WEq t1' t2', n2)
  end.

Fixpoint num_cmd (c : cmd) (k : counters) : cmd * counters :=
  match c with
  | CSkip | CPop _ => (c, k)
  | CAssign x t => let '(t', n) := num_term t (n_rd k) in (CAssign x t', with_rd k n)
  | CSet a i t =>
      let '(i', n1) := num_term i (n_rd k) in
      let '(t', n2) := num_term t n1 in
      (CSet a i' t', with_rd k n2)
  | CSeq c1 c2 =>
      let '(c1', k1) := num_cmd c1 k in
      let '(c2', k2) := num_cmd c2 k1 in
      (CSeq c1' c2', k2)
  | CIf b c1 c2 =>
      let '(b', n) := num_cond b (n_rd k) in
      let '(c1', k1) := num_cmd c1 (with_rd k n) in
      let '(c2', k2) := num_cmd c2 k1 in
      (CIf b' c1' c2', k2)
  | CWhile _ _ b inv body =>
      let r := cl_name (n_cl k) in
      let lp := loop_name (n_loop k) in
      let '(b', n) := num_cond b (n_rd k) in
      let '(body', k1) := num_cmd body (mkCnt n (S (n_cl k)) (S (n_loop k))) in
      (CWhile r lp b' inv body', k1)
  | CCall _ p => (CCall (cl_name (n_cl k)) p, mkCnt (n_rd k) (S (n_cl k)) (n_loop k))
  end.

Definition num_proc (pr : wproc) (k : counters) : wproc * counters :=
  let '(body, k1) := num_cmd (pr_body pr) k in
  (mkProc (pr_name pr) (pr_pre pr) (pr_post pr) (pr_mod pr) body, k1).

Fixpoint num_procs (procs : list wproc) (k : counters) : list wproc * counters :=
  match procs with
  | [] => ([], k)
  | pr :: procs' =>
      let '(pr', k1) := num_proc pr k in
      let '(procs'', k2) := num_procs procs' k1 in
      (pr' :: procs'', k2)
  end.

Definition number (W : wprog) : wprog :=
  let '(procs, k) := num_procs (w_procs W) (mkCnt 0 0 0) in
  let '(main, _) := num_cmd (w_main W) k in
  mkWProg (w_delta W) procs (w_pre W) main (w_post W).

(** ** The numbers of the reads grow

    Along a term, a condition and a command the counter of the reads
    does not go down. *)

Lemma num_term_le : forall t n t' n', num_term t n = (t', n') -> n <= n'.
Proof.
  induction t as [x | z | t1 IH1 t2 IH2 | t1 IH1 t2 IH2 | a | r a i IH]; intros n t' n' E; cbn [num_term] in E.
  - injection E as _ <-. lia.
  - injection E as _ <-. lia.
  - destruct (num_term t1 n) as [t1' n1] eqn:E1. destruct (num_term t2 n1) as [t2' n2] eqn:E2.
    injection E as _ <-. specialize (IH1 _ _ _ E1). specialize (IH2 _ _ _ E2). lia.
  - destruct (num_term t1 n) as [t1' n1] eqn:E1. destruct (num_term t2 n1) as [t2' n2] eqn:E2.
    injection E as _ <-. specialize (IH1 _ _ _ E1). specialize (IH2 _ _ _ E2). lia.
  - injection E as _ <-. lia.
  - destruct (num_term i n) as [i' n1] eqn:E1. injection E as _ <-. specialize (IH _ _ _ E1). lia.
Qed.

Lemma num_cond_le : forall b n b' n', num_cond b n = (b', n') -> n <= n'.
Proof.
  intros b n b' n' E.
  destruct b as [t1 t2 | t1 t2 | t1 t2]; cbn [num_cond] in E;
    destruct (num_term t1 n) as [t1' n1] eqn:E1; destruct (num_term t2 n1) as [t2' n2] eqn:E2;
    injection E as _ <-; pose proof (num_term_le _ _ _ _ E1); pose proof (num_term_le _ _ _ _ E2); lia.
Qed.

Lemma num_cmd_le : forall c k c' k', num_cmd c k = (c', k') -> n_rd k <= n_rd k'.
Proof.
  induction c as [ | x t | a i t | b | c1 IH1 c2 IH2 | b c1 IH1 c2 IH2 | r lp b inv body IH | r p];
    intros k c' k' E; cbn [num_cmd] in E.
  - injection E as _ <-. lia.
  - destruct (num_term t (n_rd k)) as [t' n] eqn:Et. injection E as _ <-. cbn. exact (num_term_le _ _ _ _ Et).
  - destruct (num_term i (n_rd k)) as [i' n1] eqn:Ei. destruct (num_term t n1) as [t' n2] eqn:Et.
    injection E as _ <-. cbn. pose proof (num_term_le _ _ _ _ Ei). pose proof (num_term_le _ _ _ _ Et). lia.
  - injection E as _ <-. lia.
  - destruct (num_cmd c1 k) as [c1' k1] eqn:E1. destruct (num_cmd c2 k1) as [c2' k2] eqn:E2.
    injection E as _ <-. specialize (IH1 _ _ _ E1). specialize (IH2 _ _ _ E2). lia.
  - destruct (num_cond b (n_rd k)) as [b' n] eqn:Eb. destruct (num_cmd c1 (with_rd k n)) as [c1' k1] eqn:E1.
    destruct (num_cmd c2 k1) as [c2' k2] eqn:E2. injection E as _ <-.
    pose proof (num_cond_le _ _ _ _ Eb). specialize (IH1 _ _ _ E1). specialize (IH2 _ _ _ E2). cbn in IH1. lia.
  - cbv zeta in E. destruct (num_cond b (n_rd k)) as [b' n] eqn:Eb.
    destruct (num_cmd body (mkCnt n (S (n_cl k)) (S (n_loop k)))) as [body' k1] eqn:E1. injection E as _ <-.
    pose proof (num_cond_le _ _ _ _ Eb). specialize (IH _ _ _ E1). cbn in IH. lia.
  - injection E as _ <-. cbn. lia.
Qed.
