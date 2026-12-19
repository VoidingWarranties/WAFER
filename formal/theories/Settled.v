(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export Trajectory.
From Coq Require Import List Bool Lia PeanoNat Compare_dec.
Import ListNotations Switch.
Module Settled.
  Definition fact := (node * bool)%type.
  Definition agrees (x:charge) (fs:list fact) := forall i v, In (i,v) fs -> x i = v.
  Definition grounded (g:graph) (x:charge) (fs:list fact) :=
    forall i v, In (i,v) fs -> x i = v /\ drives g x v i.
  Fixpoint lookup (fs:list fact) i :=
    match fs with
    | [] => None
    | (j,v)::l => if Nat.eqb i j then Some v else lookup l i
    end.
  Lemma lookup_in fs i v : lookup fs i = Some v -> In (i,v) fs.
  Proof.
    induction fs as [|[j b] fs IH]; [discriminate|]. cbn.
    destruct (Nat.eqb i j) eqn:E; [apply Nat.eqb_eq in E|auto].
    intro H. injection H as ->. subst. now left.
  Qed.
  Definition seed n fs := tabulate n (lookup fs).
  Lemma seed_ok n x fs : agrees x fs -> fits x (seed n fs).
  Proof. intro H. apply tab_fits. intros i v _ E. apply H. now apply lookup_in. Qed.
  Definition sensed (v:option bool) (b:bool) :=
    match v with Some x => Bool.eqb x b | None => false end.
  Lemma sensed_ok v b : sensed v b = true -> v = Some b.
  Proof. destruct v as [[|]|],b; simpl; congruence. Qed.
  Definition contains (s:cube) (fs:list fact) :=
    forallb (fun '(i,b) => sensed (read s i) b) fs.
  Lemma contains_ok x s fs : fits x s -> contains s fs = true -> agrees x fs.
  Proof.
    intros X H i v I. apply X,sensed_ok. unfold contains in H.
    rewrite forallb_forall in H. exact (H _ I).
  Qed.
  Definition powered g s (fs:list fact) :=
    let drv := resolve g s in
    contains s fs && forallb (fun '(i,b) => sensed (drv i) b) fs.
  Lemma powered_ok g x s fs : fits x s -> powered g s fs = true -> grounded g x fs.
  Proof.
    intros X H i v I. unfold powered in H. apply andb_true_iff in H as [A B].
    split; [exact (contains_ok _ _ _ X A _ _ I)|].
    apply (resolve_ok _ _ _ _ _ X),sensed_ok.
    rewrite forallb_forall in B. exact (B _ I).
  Qed.
  Definition same x y :=
    match x,y with
    | Some a, Some b => Bool.eqb a b
    | None, None => true
    | _,_ => false
    end.
  Fixpoint equal (s t:cube) :=
    match s,t with
    | x::s,y::t => same x y && equal s t
    | [],[] => true
    | _,_ => false
    end.
  Lemma equal_ok s t : equal s t = true -> s = t.
  Proof.
    revert t. induction s as [|x s IH]; intros [|y t]; try discriminate; [reflexivity|].
    cbn [equal]. rewrite andb_true_iff. intros [A B].
    f_equal; [destruct x as [[|]|],y as [[|]|]; simpl in A; congruence|auto].
  Qed.
  Definition stable net m s := equal (propagate net m s) s.
  Lemma steady net m k x y s : fits x s -> stable net m s = true ->
    ticks net m k x y -> fits y s.
  Proof.
    intros X E H. apply equal_ok in E. induction H; [exact X|].
    apply IHticks. now rewrite <- E; apply (one_round _ _ _ _ _ X H).
  Qed.
  Definition reached net m k s := let s' := settle net m k s in stable net m s'.
  Lemma reached_ok net m k l x y s :
    fits x s -> reached net m k s = true ->
    ticks net m (k+l) x y -> fits y (settle net m k s).
  Proof.
    intros X E T. destruct (Trajectory.split _ _ _ _ _ _ T) as [z [Z F]].
    exact (steady _ _ _ _ _ _ (settling _ _ _ _ _ _ X Z) E F).
  Qed.
  Fixpoint through net m k s fs :=
    contains s fs &&
    match k with
    | 0 => true
    | S n => through net m n (propagate net m s) fs
    end.
  Lemma through_ok net m k x s fs :
    fits x s -> through net m k s fs = true ->
    forall j y, j <= k -> ticks net m j x y -> agrees y fs.
  Proof.
    intros X H j y J T. revert k J s X H. induction T; intros k J s X H0.
    - destruct k; cbn [through] in H0; apply andb_true_iff in H0 as [C _];
        exact (contains_ok _ _ _ X C).
    - destruct k; [lia|]. cbn [through] in H0. apply andb_true_iff in H0 as [_ C].
      exact (IHT k ltac:(lia) _ (one_round _ _ _ _ _ X H) C).
  Qed.
  Lemma through_more net m k x s fs :
    fits x s -> through net m k s fs = true -> reached net m k s = true ->
    forall j y, ticks net m j x y -> agrees y fs.
  Proof.
    intros X H R j y T. destruct (le_dec j k).
    - exact (through_ok _ _ _ _ _ _ X H _ _ l T).
    - replace j with (k+(j-k)) in T by lia.
      assert (C:contains (settle net m k s) fs = true).
      { clear R X T n. revert s H. induction k; intros s H;
          cbn [through] in H; apply andb_true_iff in H as [A B]; [exact A|apply IHk; exact B]. }
      exact (contains_ok _ _ _ (reached_ok _ _ _ _ _ _ _ X R T) C).
  Qed.
End Settled.
