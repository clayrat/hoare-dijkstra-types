(* Чтение и запись одной переменной состояния в тотальной модели.

   Сопровождает план лекции 10, раздел «Хоаров тип над монолитным
   состоянием»: read x и write x a выражаются через get, put, bind и conseq
   из MonoHTT.v. Переменная задана проекцией proj : S → T и обновлением
   upd : S → T → S; законов о них не требуется.

   Перенесено без изменений из черновой проверки от 02.12.2026
   (Rocq 9.1.1, без аксиом). *)

From Hoare.Model Require Import MonoHTT.

Section ReadWrite.
Variables (S T : Type) (proj : S -> T) (upd : S -> T -> S).

Definition read : ST S (fun _ => True) T (fun r s s' => r = proj s /\ s' = s).
Proof.
  refine (conseq S (bind S (get S) (fun s0 => ret S (proj s0))) _ _).
  - intros s _. split; [exact I|]. intros x t _. exact I.
  - intros x s s' _ [x0 [t [[E1 E2] [E3 E4]]]]. subst. auto.
Defined.

Definition write (v : T) : ST S (fun _ => True) unit (fun _ s s' => s' = upd s v).
Proof.
  refine (conseq S (bind S (get S) (fun s0 => put S (upd s0 v))) _ _).
  - intros s _. split; [exact I|]. intros x t _. exact I.
  - intros x s s' _ [x0 [t [[E1 E2] E3]]]. subst. reflexivity.
Defined.
End ReadWrite.

Print Assumptions read.
Print Assumptions write.
