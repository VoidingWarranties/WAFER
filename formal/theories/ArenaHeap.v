(* SPDX-License-Identifier: Apache-2.0 *)
(* Dense array representation. The invariant covers all representable
   indices, including the zero slot and out-of-bounds default reads. *)
From Sable Require Export ArenaWord.
From Coq Require Import List NArith ZArith PeanoNat Bool Lia Uint63.
From Coq Require PArray.
Import ListNotations.
Module ArenaHeap.
  Import TreeHeap ArenaWord.
  Local Opaque num high.
  Local Open Scope nat_scope.
  Definition refs:=(int*int)%type.
  Definition decode (p:refs):=(num (fst p),num (snd p)).
  Definition zeroes:refs:=(0%uint63,0%uint63).
  Record bank:=Bank {free:int; cells:A.array refs}.
  Definition room b:=A.length (cells b).
  Definition lookup b i:=A.get (cells b) i.
  Definition fresh n:=Bank 1 (A.make n zeroes).
  Definition extend b l r:=Bank (free b+1)%uint63 (A.set (cells b) (free b) (l,r)).
  Definition allowed size:=(0<?size)%uint63 && (size<=?A.max_length)%uint63.
  Definition fits b:=(free b<?room b)%uint63.
  Definition represents h b:=
    num (free b)=top h /\ num (free b)<=num (room b) /\
    forall i,decode (lookup b i)=TreeHeap.lookup h (num i).
  Lemma empty n:allowed n=true -> represents [] (fresh n) /\ room (fresh n)=n.
  Proof.
    unfold allowed. rewrite andb_true_iff,num_lt,zero. intros [B L].
    unfold represents,room,lookup,fresh. cbn [free cells]. rewrite A.length_make,L,one.
    split;[|reflexivity]. split;[reflexivity|]. split;[exact B|].
    intro i. rewrite A.get_make. unfold decode,zeroes. cbn [fst snd]. now rewrite zero.
  Qed.
  Lemma size b l r:room (extend b l r)=room b.
  Proof. exact (A.length_set _ (cells b) (free b) (l,r)). Qed.
  Lemma append h b l r:represents h b -> fits b=true ->
    represents (add h (num l) (num r)) (extend b l r).
  Proof.
    intros [N [B E]] F. unfold fits in F. apply num_lt in F. unfold represents.
    rewrite size. cbn [extend free]. rewrite (less _ _ F). split.
    - rewrite N. reflexivity.
    - split;[exact F|].
      intro i. unfold lookup,extend. cbn [cells].
      rewrite (read_write (cells b) (free b) (l,r) i F),N. cbn [add TreeHeap.lookup].
      destruct (Nat.eqb (num i) (top h));[reflexivity|apply E].
  Qed.
  Lemma usable h b:represents h b -> top h<num (room b) -> fits b=true.
  Proof. intros [E _] H. unfold fits. apply num_lt. now rewrite E. Qed.
  Lemma left h b i:represents h b ->
    num (fst (lookup b i))=fst (TreeHeap.lookup h (num i)).
  Proof. intros [_ [_ E]]. exact (f_equal fst (E i)). Qed.
  Lemma right h b i:represents h b ->
    num (snd (lookup b i))=snd (TreeHeap.lookup h (num i)).
  Proof. intros [_ [_ E]]. exact (f_equal snd (E i)). Qed.
End ArenaHeap.
