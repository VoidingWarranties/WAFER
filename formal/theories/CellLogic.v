(* SPDX-License-Identifier: Apache-2.0 *)
(* Normalized, positive-power SKY130 HD contracts. Each product contains
   (argument index, inversion) pairs. An empty product is high and an
   empty sum is low. Sequential cells are cut at the rising clock edge. *)
From WAFER Require Export Cut.
From Coq Require Import List Bool.
Import ListNotations Blast.

Module CellLogic.
  Definition term := (nat * bool)%type.
  Definition product := list term.
  Definition dnf := list product.
  Inductive effect :=
    | Passive | Buffer | Rising | Combinational (expr:dnf).
  Record device := Device {
    behavior: effect;
    args: list int;
    dest: int;
    slot: int
  }.
  Definition concrete : Algebra bool :=
    {| k := fun b => b; flip := negb; meet := andb |}.
  Section Logic.
    Context {T:Set} (a:Algebra T).
    Definition literal (ins:list T) (t:term) :=
      let v := nth (fst t) ins (k a false) in
      if snd t then flip a v else v.
    Definition conjunction (ins:list T) (ts:product) :=
      fold_left (fun acc t => meet a acc (literal ins t)) ts (k a true).
    Definition evaluate (ins:list T) (f:dnf) :=
      fold_left (fun acc p => join a acc (conjunction ins p)) f (k a false).
    Definition write (s:PArray.array T) i v := PArray.set s i v.
    Definition update (read:int -> T) (s:PArray.array T) (d:device) :=
      match behavior d with
      | Passive => s
      | Buffer => write s (dest d) (PArray.get s (hd 0%uint63 (args d)))
      | Combinational f =>
          write s (dest d) (evaluate (map (PArray.get s) (args d)) f)
      | Rising => write s (dest d) (read (slot d))
      end.
  End Logic.

  Section Simulation.
    Context {T:Set} (a:Algebra T) (D:T -> bool -> Prop) (A:Sound a D).
    Lemma nth_ok us xs :
      Forall2 D us xs -> forall n, D (nth n us (k a false)) (nth n xs false).
    Proof.
      intro H. induction H; intros [|n]; cbn [nth]; try apply (k_ok _ _ A); auto.
    Qed.
    Lemma literal_ok us xs t :
      Forall2 D us xs -> D (literal a us t) (literal concrete xs t).
    Proof.
      intro H. unfold literal. destruct (snd t);
        [apply (flip_ok _ _ A)|]; exact (nth_ok _ _ H _).
    Qed.
    Lemma conjunction_ok us xs ts :
      Forall2 D us xs -> D (conjunction a us ts) (conjunction concrete xs ts).
    Proof.
      intro H. unfold conjunction.
      assert (E : D (k a true) (k concrete true)) by exact (k_ok _ _ A true).
      revert E. generalize (k a true) (k concrete true).
      induction ts as [|t ts IH]; intros u x X; [exact X|].
      cbn [fold_left]. apply IH. apply (meet_ok _ _ A); [exact X|now apply literal_ok].
    Qed.
    Lemma evaluate_ok us xs f :
      Forall2 D us xs -> D (evaluate a us f) (evaluate concrete xs f).
    Proof.
      intro H. unfold evaluate.
      assert (E : D (k a false) (k concrete false)) by exact (k_ok _ _ A false).
      revert E. generalize (k a false) (k concrete false).
      induction f as [|t f IH]; intros u x X; [exact X|].
      cbn [fold_left]. apply IH.
      replace (join concrete x (conjunction concrete xs t)) with
        (x || conjunction concrete xs t) by now destruct x,(conjunction concrete xs t).
      apply (join_ok _ _ A); [exact X|now apply conjunction_ok].
    Qed.
    Definition paired (s:PArray.array T) (b:PArray.array bool) :=
      PArray.length s = PArray.length b /\ forall i, D (PArray.get s i) (PArray.get b i).
    Lemma fresh n u x : D u x -> paired (PArray.make n u) (PArray.make n x).
    Proof.
      intro H. split; [now rewrite !PArray.length_make|].
      intro i. now rewrite !PArray.get_make.
    Qed.
    Lemma write_ok s b i u x :
      paired s b -> D u x -> paired (write s i u) (write b i x).
    Proof.
      intros [L R] E. unfold write. split; [now rewrite !PArray.length_set|].
      intro j. destruct (i =? j)%uint63 eqn:I.
      - apply Uint63.eqb_spec in I. subst j.
        case_eq (i <? PArray.length s)%uint63; intro B.
        + rewrite PArray.get_set_same by exact B.
          rewrite PArray.get_set_same by now rewrite <- L. exact E.
        + pose proof (R i) as X.
          rewrite PArray.get_out_of_bounds in X by exact B.
          rewrite PArray.get_out_of_bounds in X by now rewrite <- L.
          rewrite PArray.get_out_of_bounds by now rewrite PArray.length_set.
          rewrite PArray.get_out_of_bounds by now rewrite PArray.length_set, <- L.
          now rewrite !PArray.default_set.
      - assert (N : i <> j) by (intro H; apply Uint63.eqb_spec in H; congruence).
        rewrite !PArray.get_set_other by assumption. apply R.
    Qed.
    Lemma reads_ok s b indices : paired s b ->
      Forall2 D (map (PArray.get s) indices) (map (PArray.get b) indices).
    Proof. intros [_ V]. induction indices; constructor; auto. Qed.
    Lemma edge_ok f g s b d : paired s b ->
      (behavior d = Rising -> D (f (slot d)) (g (slot d))) ->
      paired (update a f s d) (update concrete g b d).
    Proof.
      intros V H. unfold update. destruct (behavior d) eqn:B; [exact V| | |];
        apply write_ok; try exact V.
      - apply (proj2 V).
      - now apply H.
      - now apply evaluate_ok, reads_ok.
    Qed.
  End Simulation.
End CellLogic.
