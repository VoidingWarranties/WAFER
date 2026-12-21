(* SPDX-License-Identifier: Apache-2.0 *)
(* Read the frozen pairs into an address heap, retaining each backward
   edge. The parallel value column exists only to justify copying the
   ROM in order. Its erasure leaves the two original references. *)
From WAFER Require Export TreeHeap TreeImage.
From Coq Require Import Uint63 List NArith Bool Lia.
From Coq Require PArray.
Import ListNotations.
Module TreeSeed.
  Import TreeHeap Sapling.
  Local Open Scope uint63_scope.
  Definition columns:=PArray.array (nat*tree).
  Definition result:=(heap*(nat*tree))%type.
  Fixpoint load (rom:TreeROM.image) n i (h:heap) k (a:columns):option result:=
    match n with
    | O=>Some (h,PArray.get a i)
    | S m=>let w:=PArray.get rom i in
      let l:=TreeROM.low w in let r:=TreeROM.high w in
      let j:=i+1 in
      if (l<=?i) && (r<=?i) && (j<?PArray.length a) then
        let x:=PArray.get a l in let y:=PArray.get a r in
        load rom m j (add h (fst x) (fst y)) (S k)
          (PArray.set a j (S k,P (snd x) (snd y)))
      else None end.
  Definition valid h (a:columns):=forall j,holds h (fst (PArray.get a j)) (snd (PArray.get a j)).
  Theorem preserves rom n i h k a:valid h a -> k=length h ->
    forall q,load rom n i h k a=Some q -> holds (fst q) (fst (snd q)) (snd (snd q)).
  Proof.
    revert i h k a. induction n as [|n IH];intros i h k a V -> q C.
    - cbn [load] in C. injection C as <-. apply V.
    - cbn [load] in C. destruct (_ && _) eqn:E;[|discriminate].
      eapply IH;[|reflexivity|exact C].
      intro j. destruct (Uint63.eq_dec (i+1) j) as [<-|K].
      + rewrite PArray.get_set_same by exact (proj2 (proj1 (andb_true_iff _ _) E)).
        apply node;apply V.
      + rewrite PArray.get_set_other by exact K. apply keep,V.
  Qed.
  Definition decode (rom:TreeROM.image):option result:=
    let n:=PArray.length rom in
    if (0<?n) && (n<=?65535) then
      load rom (Z.to_nat (to_Z n)) 0 [] O (PArray.make (n+1) (O,T))
    else None.
  Theorem exact rom q:decode rom=Some q ->
    holds (fst q) (fst (snd q)) (snd (snd q)).
  Proof.
    unfold decode. destruct (_ && _);[|discriminate]. intro V.
    eapply preserves;[|reflexivity|exact V].
    intro j. rewrite PArray.get_make. exact leaf.
  Qed.
  Local Open Scope N_scope.
  Definition verified p:=match p:option result with
    | Some (h,(k,t))=>
      (N.of_nat (length h)=?22178) && (N.of_nat k=?22178) &&
      TreeSearch.same t TreeBoot.program
    | _=>false end.
  Definition rom:=decode TreeImage.firmware.
  Definition cells (q:option result):=match q with Some (h,_)=>h|_=>[] end.
  Definition contents:=cells rom.
  Definition root:=length contents.
  Local Opaque TreeBoot.program TreeImage.firmware.
  Lemma recognized q:
    (forall z,q=Some z -> holds (fst z) (fst (snd z)) (snd (snd z))) ->
    verified q=true -> N.of_nat (length (cells q))=22178 /\
    holds (cells q) (length (cells q)) TreeBoot.program.
  Proof.
    destruct q as [[h [k t]]|];intros X;[|discriminate].
    specialize (X _ eq_refl). cbn [verified cells]. rewrite !andb_true_iff,!N.eqb_eq,TreeSearch.equal.
    intros [[L K] <-]. split;[exact L|]. replace (length h) with k by lia. exact X.
  Qed.
  Local Transparent TreeBoot.program TreeImage.firmware.
  Lemma certificate:verified rom=true.
  Proof. vm_compute. reflexivity. Qed.
  Theorem frozen:N.of_nat root=22178 /\ holds contents root TreeBoot.program.
  Proof. exact (recognized rom (exact TreeImage.firmware) certificate). Qed.
End TreeSeed.
