(* SPDX-License-Identifier: Apache-2.0 *)
(* Second pass of collection. Materialize each marked pair once, using
   the relocation of its children. The reference addresses returned
   to all roots agree with the specified collection. *)
From WAFER Require Export ArenaMark.
From Coq Require Import List NArith ZArith PeanoNat Bool Lia Uint63.
From Coq Require PArray.
Import ListNotations.
Module ArenaCopy.
  Import TreeHeap ArenaWord ArenaHeap ArenaMark.
  Local Open Scope nat_scope.
  Local Opaque num high.
  Record parcel:=Parcel {dest:bank; table:A.array int}.
  Definition empty n:=Parcel (fresh n) (A.make n 0%uint63).
  Definition locate q i:=A.get (table q) i.
  Definition step q x:=Parcel
    (extend (dest q) (locate q (first x)) (locate q (second x)))
    (A.set (table q) (address x) (free (dest q))).
  Definition copy b ds:=fold_left step (plan b ds) (empty (room b)).
  Definition full n p q:=represents (target p) (dest q) /\ room (dest q)=n /\
    A.length (table q)=n /\ forall i,num (locate q i)=index p (num i).
  Lemma begin n:allowed n=true -> full n (Move [] (fun _=>0)) (empty n).
  Proof.
    intro W. destruct (ArenaHeap.empty _ W) as [B C]. split;[exact B|].
    split;[exact C|]. unfold locate,empty. cbn [table index]. split.
    - apply ArenaWord.make. exact (proj2 (proj1 (andb_true_iff _ _) W)).
    - intro i. rewrite A.get_make. exact zero.
  Qed.
  Lemma more n p q l r i:full n p q -> num i<num n -> S (top (target p))<=num n ->
    full n (push p (num i) (num l) (num r)) (step q (Copy i l r)).
  Proof.
    intros [B [C [D E]]] I L.
    unfold full. cbn [push step dest target index first second address table].
    split.
    - rewrite <- !E. apply ArenaHeap.append;[exact B|].
      apply (usable _ _ B). now rewrite C.
    - rewrite size,A.length_set. split;[exact C|]. split;[exact D|].
      intro j. unfold locate,step. cbn [table address].
      rewrite read_write by now rewrite D. destruct (Nat.eqb (num j) (num i)).
      + exact (proj1 B).
      + exact (E j).
  Qed.
  Lemma rebuild n p ts:allowed n=true -> records (num n) p ts ->
    full n p (fold_left step ts (empty n)).
  Proof.
    intros B T. induction T as [|p ts i l r R IH H K];[exact (begin _ B)|].
    rewrite fold_left_app. exact (more _ _ _ _ _ _ IH H K).
  Qed.
  Theorem correct h b ds:allowed (room b)=true -> represents h b ->
    full (room b) (compact h (map num ds)) (copy b ds).
  Proof. intros W X. exact (rebuild _ _ _ W (complete _ _ _ W X)). Qed.
  Lemma roots h b ds:allowed (room b)=true -> represents h b ->
    map num (map (locate (copy b ds)) ds)=map (index (compact h (map num ds))) (map num ds).
  Proof.
    intros H R. rewrite !map_map. apply map_ext.
    exact (proj2 (proj2 (proj2 (correct h b ds H R)))).
  Qed.
End ArenaCopy.
