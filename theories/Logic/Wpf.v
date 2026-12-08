(** * Operations on the formulas of wp

    [wpf] of lecture 9 (Refine/Wp.v) is the nested formula of both
    algorithms: the index of a body of algorithm 2 (HoareTy/Index.v),
    [wp] of algorithm 1 (Vc/Wp.v) and of the heap variant (Heap/Wp.v).
    Their shared operations:

    - [walls xs w]: ∀x₁ … ∀xₙ. w, the binders of the copies of
      [modifies] at a call or a loop; [flatten_walls]: the binders give
      no obligations of their own;
    - [wmap f w]: [f] in every goal and hypothesis; [wsubst] puts terms
      for names with [fsubst] of lecture 9, [wsubst_node] a term for the
      node [len a] with [fsubst_node] of its solver: [len a] is no
      variable that [fsubst] could replace;
    - [wlens w]: the names under [len] in [w], in the order of their
      occurrence; [wlens_wmap]: [wmap f] adds to them what [f] adds in
      a formula.

    The substitution goes through the binders without renaming.  It is
    applied where it captures nothing: why, see Vc/Wp.v.  The module
    depends on lecture 9 only. *)

From Stdlib Require Import String List.
Import ListNotations.
From Liquid.Logic Require Import Formula Subst.
From Liquid.Refine Require Import Wp(wpf(..), flatten).
From Liquid.Solver Require Import Diff(node(..)).
From Liquid.Solver Require Import Elim(fsubst_node).

Local Open Scope list_scope.

(** ** Binders *)

(** [∀x₁ … ∀xₙ. w]. *)
Fixpoint walls (xs : list string) (w : wpf) : wpf :=
  match xs with [] => w | x :: xs' => WAll x (walls xs' w) end.

Lemma flatten_walls : forall H xs w, flatten H (walls xs w) = flatten H w.
Proof. intros H xs w. induction xs as [|x xs IH]; cbn; [reflexivity | exact IH]. Qed.

(** ** Substitution *)

Fixpoint wmap (f : formula -> formula) (w : wpf) : wpf :=
  match w with
  | WGoal l g => WGoal l (f g)
  | WAnd w1 w2 => WAnd (wmap f w1) (wmap f w2)
  | WImp h w' => WImp (f h) (wmap f w')
  | WAll x w' => WAll x (wmap f w')
  end.

Definition wsubst (s : subst) (w : wpf) : wpf := wmap (fsubst s) w.

Definition wsubst_node (n : node) (t : term) (w : wpf) : wpf := wmap (fsubst_node n t) w.

(** ** The names under [len] *)

Fixpoint wlens (w : wpf) : list string :=
  match w with
  | WGoal _ g => flens g
  | WAnd w1 w2 => wlens w1 ++ wlens w2
  | WImp h w' => flens h ++ wlens w'
  | WAll _ w' => wlens w'
  end.

Lemma wlens_wmap : forall (f : formula -> formula) (Q : string -> Prop) w,
  (forall p a, In a (flens (f p)) -> In a (flens p) \/ Q a) ->
  forall a, In a (wlens (wmap f w)) -> In a (wlens w) \/ Q a.
Proof.
  intros f Q w Hf. induction w as [l g | w1 IH1 w2 IH2 | h w IH | x w IH]; intros a; cbn [wmap wlens].
  - apply Hf.
  - rewrite !in_app_iff. intros [Hin | Hin]; [apply IH1 in Hin | apply IH2 in Hin]; tauto.
  - rewrite !in_app_iff. intros [Hin | Hin]; [apply Hf in Hin | apply IH in Hin]; tauto.
  - apply IH.
Qed.
