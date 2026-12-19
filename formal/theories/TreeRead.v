(* SPDX-License-Identifier: Apache-2.0 *)
(* A concrete terminal heap determines all its reachable values.
   Unreachable pairs and addresses chosen by GC are unobservable. *)
From Sable Require Export TreeArena TreeStage.
From Coq Require Import List NArith PeanoNat Bool Lia.
Import ListNotations.
Module TreeRead.
  Import TreeHeap TreeArena Sapling.
  Local Open Scope nat_scope.
  Lemma earlier h i t:holds h i t -> i<>0 ->
    fst (lookup h i)<i /\ snd (lookup h i)<i.
  Proof.
    intro R. induction R as [|h i t l r C IH|h l r x y X _ Y _];intro D.
    - contradiction.
    - unfold add. cbn [lookup]. destruct (Nat.eqb_spec i (top h));[|now apply IH].
      unfold top in *. pose proof (range _ _ _ C). lia.
    - unfold add. cbn [lookup]. rewrite Nat.eqb_refl. cbn [fst snd].
      unfold top. pose proof (range _ _ _ X). pose proof (range _ _ _ Y). lia.
  Qed.
  Fixpoint visit n h i:tree:=match n with
    | O=>T
    | S k=>if Nat.eqb i 0 then T else
        P (visit k h (fst (lookup h i))) (visit k h (snd (lookup h i))) end.
  Lemma read n h i t:holds h i t -> i<=n -> visit n h i=t.
  Proof.
    revert i t. induction n as [|n IH];intros i t K N0;
      pose proof (iszero _ _ _ K) as Z;destruct t as [|x y];destruct i as [|i];
      try discriminate;try reflexivity;try lia.
    destruct (earlier _ _ _ K ltac:(lia)) as [L R].
    destruct (children _ _ _ K) as [X Y]. cbn [car cdr] in X,Y.
    cbn [visit Nat.eqb]. f_equal;[apply IH;[exact X|lia]|apply IH;[exact Y|lia]].
  Qed.
  Definition restore a:=TreeStore.Store
    (map (visit (length (ram a)) (ram a)) (data a)) (words a).
  Theorem exact a s:relates a s -> restore a=s.
  Proof.
    destruct a as [h is rs],s as [ts ws]. intros [P Q].
    cbn [ram data words TreeStore.words TreeStore.data] in P,Q.
    unfold restore. cbn [ram data words]. subst ws. f_equal.
    induction P as [|i t is ts H K IH];[reflexivity|].
    cbn [map]. rewrite IH. f_equal. apply read;[exact H|exact (range _ _ _ H)].
  Qed.
  Definition project (s:TreeBus.slots*arena):=(fst s,restore (snd s)).
  Lemma recover x y:state x y -> project x=y.
  Proof.
    intros [E K]. unfold project. rewrite E,(exact _ _ K). symmetry. apply surjective_pairing.
  Qed.
End TreeRead.
