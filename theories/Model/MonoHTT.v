(* Хоаров тип над монолитным состоянием и его связь с дейкстровым индексом.

   Сопровождает план лекции 10 (TT-course-notes/plan-hoare.md, раздел
   «Хоаров тип над монолитным состоянием»). Состояние S — произвольный тип
   без структуры: ни PCM, ни разделяющей конъюнкции здесь нет.

   Что проверено:
   1. В тотальной модели (Π по состояниям с P от Σ по результату и состоянию
      с Q) определимы ret, bind, get, put и правило следствия.
   2. Перевод хоарова типа в дейкстров индекс wOf согласован с ret и bind.
   3. Перевод туда-обратно: Хоар → Дейкстра → Хоар сохраняет предусловие и
      постусловие (при предусловии); Дейкстра → Хоар → Дейкстра сохраняет
      монотонные конъюнктивные индексы. Образ wOf и wp демонического
      отношения монотонны и конъюнктивны; ангельский выбор — контрпример.
   4. В модели с топливом (частичная корректность) определим цикл while
      с инвариантом.

   Сборка: в составе проекта через _CoqProject, логический путь Hoare.Model
   (Rocq 9.1.1, без аксиом). *)

Section HoareState.
Variable S : Type.

Definition Pre := S -> Prop.
Definition Post (A : Type) := A -> S -> S -> Prop.   (* результат, начальное, конечное *)

(* --- 1. Тотальная модель --- *)

Definition ST (P : Pre) (A : Type) (Q : Post A) : Type :=
  forall s : S, P s -> { xs : A * S | Q (fst xs) s (snd xs) }.

Definition ret {A} (x : A) : ST (fun _ => True) A (fun r s s' => r = x /\ s' = s).
Proof. intros s _. exists (x, s). simpl. auto. Defined.

Definition bind {A B} {P1 : Pre} {Q1 : Post A} {P2 : A -> Pre} {Q2 : A -> Post B}
  (c : ST P1 A Q1) (k : forall x, ST (P2 x) B (Q2 x)) :
  ST (fun s => P1 s /\ forall x t, Q1 x s t -> P2 x t) B
     (fun y s s' => exists x t, Q1 x s t /\ Q2 x y t s').
Proof.
  intros s [p1 H].
  destruct (c s p1) as [[x t] q1]. simpl in q1.
  destruct (k x t (H x t q1)) as [[y s'] q2]. simpl in q2.
  exists (y, s'). simpl. exists x, t. auto.
Defined.

Definition get : ST (fun _ => True) S (fun r s s' => r = s /\ s' = s).
Proof. intros s _. exists (s, s). simpl. auto. Defined.

Definition put (v : S) : ST (fun _ => True) unit (fun _ s s' => s' = v).
Proof. intros s _. exists (tt, v). reflexivity. Defined.

Definition conseq {A} {P P' : Pre} {Q Q' : Post A}
  (c : ST P A Q)
  (Hp : forall s, P' s -> P s)
  (Hq : forall x s s', P' s -> Q x s s' -> Q' x s s') : ST P' A Q'.
Proof.
  intros s p'. destruct (c s (Hp s p')) as [[x s'] q].
  exists (x, s'). simpl in *. auto.
Defined.

(* --- 2. Перевод в дейкстров индекс --- *)

Definition WP (A : Type) := (A -> S -> Prop) -> S -> Prop.

Definition wOf {A} (P : Pre) (Q : Post A) : WP A :=
  fun p s => P s /\ forall x s', Q x s s' -> p x s'.

Definition wret {A} (x : A) : WP A := fun p s => p x s.
Definition wbind {A B} (w1 : WP A) (w2 : A -> WP B) : WP B :=
  fun p s => w1 (fun x t => w2 x p t) s.

Lemma ret_index_agrees {A} (x : A) :
  forall p s, wOf (fun _ => True) (fun r s s' => r = x /\ s' = s) p s <-> wret x p s.
Proof.
  unfold wOf, wret. intros p s. split.
  - intros [_ H]. apply H. auto.
  - intros H. split; [exact I|]. intros r s' [-> ->]. exact H.
Qed.

(* Индекс хоарова bind — это дейкстров bind, записанный парой (пред, пост). *)
Lemma bind_index_agrees {A B} (P1 : Pre) (Q1 : Post A) (P2 : A -> Pre) (Q2 : A -> Post B) :
  forall p s,
    wOf (fun s => P1 s /\ forall x t, Q1 x s t -> P2 x t)
        (fun y s s' => exists x t, Q1 x s t /\ Q2 x y t s') p s
    <-> wbind (wOf P1 Q1) (fun x => wOf (P2 x) (Q2 x)) p s.
Proof.
  unfold wOf, wbind. intros p s. split.
  - intros [[p1 H] K]. split; [exact p1|].
    intros x t q1. split; [exact (H x t q1)|].
    intros y s' q2. apply K. exists x, t. auto.
  - intros [p1 H]. split.
    + split; [exact p1|]. intros x t q1. exact (proj1 (H x t q1)).
    + intros y s' [x [t [q1 q2]]]. exact (proj2 (H x t q1) y s' q2).
Qed.

(* --- 3. Перевод туда-обратно --- *)

Definition preOf {A} (w : WP A) : Pre := fun s => w (fun _ _ => True) s.
Definition postOf {A} (w : WP A) : Post A := fun x s s' => forall p, w p s -> p x s'.

Lemma roundtrip_pre {A} (P : Pre) (Q : Post A) :
  forall s, preOf (wOf P Q) s <-> P s.
Proof. unfold preOf, wOf. intros s. split; [intros [H _]; exact H | auto]. Qed.

Lemma roundtrip_post {A} (P : Pre) (Q : Post A) :
  forall x s s', postOf (wOf P Q) x s s' <-> (P s -> Q x s s').
Proof.
  unfold postOf, wOf. intros x s s'. split.
  - intros H p. apply (H (fun x s' => Q x s s')). auto.
  - intros H p [ps K]. apply K. auto.
Qed.

Definition monotone {A} (w : WP A) :=
  forall (p q : A -> S -> Prop), (forall x s', p x s' -> q x s') -> forall s, w p s -> w q s.

(* Если w вообще выполним в s, то он выполняется и на пересечении
   всех постусловий, на которых выполняется в s. *)
Definition conjunctive {A} (w : WP A) :=
  forall s, w (fun _ _ => True) s -> w (fun x s' => forall p, w p s -> p x s') s.

Lemma roundtrip_w {A} (w : WP A) :
  monotone w -> conjunctive w ->
  forall p s, wOf (preOf w) (postOf w) p s <-> w p s.
Proof.
  intros Hm Hc p s. unfold wOf, preOf, postOf. split.
  - intros [Ht K]. apply (Hm _ _ K). apply Hc. exact Ht.
  - intros Hw. split.
    + apply (Hm p); auto.
    + intros x s' H. apply H. exact Hw.
Qed.

(* Образ перевода состоит из монотонных конъюнктивных индексов. *)
Lemma wOf_monotone {A} (P : Pre) (Q : Post A) : monotone (wOf P Q).
Proof. unfold monotone, wOf. intros p q Hpq s [ps K]. auto. Qed.

Lemma wOf_conjunctive {A} (P : Pre) (Q : Post A) : conjunctive (wOf P Q).
Proof.
  unfold conjunctive, wOf. intros s [ps _]. split; [exact ps|].
  intros x s' q p [_ K]. auto.
Qed.

(* wp команды, заданной отношением и прочитанной демонически: сюда входят
   частичные детерминированные команды при частичной корректности. *)
Definition wrel {A} (R : S -> A -> S -> Prop) : WP A :=
  fun p s => forall x s', R s x s' -> p x s'.

Lemma wrel_monotone {A} (R : S -> A -> S -> Prop) : monotone (wrel R).
Proof. unfold monotone, wrel. auto. Qed.

Lemma wrel_conjunctive {A} (R : S -> A -> S -> Prop) : conjunctive (wrel R).
Proof. unfold conjunctive, wrel. intros s _ x s' r p H. apply H. exact r. Qed.

(* Ангельский выбор между true и false монотонен, но не конъюнктивен:
   перевод туда-обратно даёт индекс, истинный даже на ложном постусловии. *)
Definition wangelic : WP bool := fun p s => p true s \/ p false s.

Lemma angelic_roundtrip_differs (s : S) :
  wOf (preOf wangelic) (postOf wangelic) (fun _ _ => False) s
  /\ ~ wangelic (fun _ _ => False) s.
Proof.
  unfold wOf, preOf, postOf, wangelic. split.
  - split.
    + left. exact I.
    + intros x s' H.
      assert (H1 : x = true) by (apply (H (fun y _ => y = true)); left; reflexivity).
      assert (H2 : x = false) by (apply (H (fun y _ => y = false)); right; reflexivity).
      congruence.
  - intros [[]|[]].
Qed.

(* --- 4. Модель с топливом: частичная корректность и цикл с инвариантом --- *)

Definition STf (P : Pre) (A : Type) (Q : Post A) : Type :=
  { run : nat -> S -> option (A * S)
  | forall k s x s', P s -> run k s = Some (x, s') -> Q x s s' }.

Fixpoint loop (b : S -> bool) (body : nat -> S -> option (unit * S))
              (k : nat) (s : S) : option (unit * S) :=
  match k with
  | O => None
  | Datatypes.S k' =>
      if b s then
        match body k' s with
        | Some (_, t) => loop b body k' t
        | None => None
        end
      else Some (tt, s)
  end.

Definition while (I : Pre) (b : S -> bool)
  (body : STf (fun s => I s /\ b s = true) unit (fun _ _ s' => I s')) :
  STf I unit (fun _ _ s' => I s' /\ b s' = false).
Proof.
  destruct body as [run Hrun].
  exists (loop b run).
  induction k as [|k IH]; intros s x s' Hs; simpl.
  - discriminate.
  - destruct (b s) eqn:Eb.
    + destruct (run k s) as [[u t]|] eqn:Er; [|discriminate].
      intros Hl. apply (IH t x s'); [|exact Hl].
      apply (Hrun k s u t); auto.
    + intros [= _ <-]. auto.
Defined.

End HoareState.

Print Assumptions bind.
Print Assumptions conseq.
Print Assumptions bind_index_agrees.
Print Assumptions roundtrip_post.
Print Assumptions roundtrip_w.
Print Assumptions wOf_conjunctive.
Print Assumptions wrel_conjunctive.
Print Assumptions angelic_roundtrip_differs.
Print Assumptions while.
