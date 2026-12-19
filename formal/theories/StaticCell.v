(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export Settled Format.
From Coq Require Import List PeanoNat Bool Lia.
Import ListNotations Switch Settled.
Module StaticCell.
  Local Open Scope nat_scope.
  Definition assignments i (xs:list bool) :=
    combine (seq i (List.length xs)) xs.
  Definition supply_inputs xs := assignments 0 (false::true::xs).
  Definition internal (n:nat) : mask := fun i => 2+n <=? i.
  Definition value (e:CellLogic.effect) (xs:list bool) (out:node) : list fact :=
    match e with
    | CellLogic.Passive | CellLogic.Rising => []
    | CellLogic.Buffer => [(out,hd false xs)]
    | CellLogic.Combinational f => [(out,CellLogic.evaluate CellLogic.concrete xs f)]
    end.
  Fixpoint all_inputs n :=
    match n with
    | 0 => [[]]
    | S k => let xs := all_inputs k in map (cons true) xs ++ map (cons false) xs
    end.
  Lemma enumerates n xs : List.length xs = n -> In xs (all_inputs n).
  Proof.
    intro H. subst. induction xs as [|[|] xs IH]; [now left| |];
      cbn [List.length all_inputs]; apply in_or_app; [left|right]; now apply in_map.
  Qed.
  Definition delay := 4.
  Definition success net xs out kind :=
    let m := internal (List.length xs) in
    let s := settle net m delay (seed (width net) (supply_inputs xs)) in
    stable net m s && safe (devices net) s &&
    powered (devices net) s (value kind xs out).
  Definition check net n out kind := forallb (fun xs => success net xs out kind) (all_inputs n).
  Definition contract net n out kind :=
    forall xs x y extra, List.length xs = n -> agrees x (supply_inputs xs) ->
      ticks net (internal n) (delay + extra) x y ->
      isolated (devices net) y /\ grounded (devices net) y (value kind xs out).
  Theorem sound net n out kind : check net n out kind = true -> contract net n out kind.
  Proof.
    unfold check,contract. rewrite forallb_forall.
    intros H xs x y k L X T. subst n.
    specialize (H xs (enumerates _ _ eq_refl)). unfold success in H.
    rewrite !andb_true_iff in H. destruct H as [[R S] D].
    pose proof (reached_ok _ _ delay k _ _ _ (seed_ok _ _ _ X) R T) as Y.
    split; [exact (safe_ok _ _ _ Y S)|exact (powered_ok _ _ _ _ Y D)].
  Qed.
  Definition stimulate (xs:list bool) (x:charge) : charge :=
    fun i => match lookup (supply_inputs xs) i with Some v => v | None => x i end.
  Lemma lookup_correct fs i v :
    NoDup (map fst fs) -> In (i,v) fs -> lookup fs i = Some v.
  Proof.
    induction fs as [|[j b] fs IH]; [contradiction|].
    cbn. intros N H. inversion N as [|? ? J K]; subst.
    destruct H as [E|I].
    - injection E as -> ->. now rewrite Nat.eqb_refl.
    - destruct (Nat.eqb i j) eqn:E; [|auto].
      apply Nat.eqb_eq in E. subst j. exfalso. apply J.
      exact (in_map (@fst nat bool) _ _ I).
  Qed.
  Lemma assigned i xs :
    map fst (assignments i xs) = seq i (List.length xs).
  Proof. revert i. induction xs; intro i; cbn [assignments List.length combine seq map]; [reflexivity|].
    f_equal. apply IHxs. Qed.
  Lemma pinout xs x : agrees (stimulate xs x) (supply_inputs xs).
  Proof.
    intros i v I. unfold stimulate. rewrite (lookup_correct _ i v); auto.
    unfold supply_inputs. rewrite assigned. apply seq_NoDup.
  Qed.
  Lemma leaves xs x i : 2 + List.length xs <= i -> stimulate xs x i = x i.
  Proof.
    intro L. unfold stimulate. destruct (lookup _ _) eqn:E; [|reflexivity].
    apply lookup_in in E. apply (in_map (@fst nat bool)) in E.
    unfold supply_inputs in E. rewrite assigned,in_seq in E. cbn in E. lia.
  Qed.
End StaticCell.
