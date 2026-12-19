(* SPDX-License-Identifier: Apache-2.0 *)
(* Initialize the actual two roots. No pre-existing heap invariant
   or assumed initial image is required. *)
From Sable Require Export TreeSeed TreeBuild TreeArena.
From Coq Require Import List NArith Bool Lia.
Import ListNotations.
Module TreeInit.
  Import TreeHeap TreeBuild.
  Local Open Scope N_scope.
  Local Opaque TreeBoot.program TreeImage.firmware TreeSeed.contents.
  Definition load k rom root xs n ys:=
    let '(c,f):=octets k rom in
    let '(m,i):=vector f xs c in
    let '(t,j):=vector f ys m in
    let '(u,b):=natural n t in
    TreeArena.Arena (add (add u i b) (top u) j) [root;top (add u i b)] [].
  Definition cost (xs ys:list N):=26084+Declarations.len xs+Declarations.len ys.
  Definition input xs (n:N) ys:=Forall (fun x=>x<256) xs /\ n<2^32 /\ Forall (fun y=>y<256) ys.
  Theorem ready k rom root xs n ys:N.of_nat k=256 ->
    size rom=22178 -> holds rom root TreeBoot.program -> input xs n ys ->
    let a:=load k rom root xs n ys in
    TreeArena.relates a (TreeImage.initial xs n ys) /\ TreeArena.usage a<=cost xs ys.
  Proof.
    intros K L P [X [B Y]]. unfold load.
    pose proof (cache k rom ltac:(lia)) as H.
    destruct (octets k rom) as [c f]. rewrite K in H. destruct H as [U [C D]].
    pose proof (bytes _ _ _ C X) as A. destruct (vector f xs c) as [m i].
    unfold built in A. cbn [fst snd] in A. destruct A as [V [I E]].
    pose proof (bytes m f ys (fun x H=>V _ _ (C _ H)) Y) as A.
    destruct (vector f ys m) as [t j]. unfold built in A. cbn [fst snd] in A.
    destruct A as [W [J F]]. pose proof (number n t 32 ltac:(lia) B) as A.
    destruct (natural n t) as [u b]. unfold built in A. cbn [fst snd] in A.
    destruct A as [G [N0 M]].
    split.
    - split;[|reflexivity]. cbn [TreeArena.data TreeArena.ram TreeImage.initial TreeStore.data].
      constructor;[apply keep,keep,G,W,V,U,P|]. constructor;[|constructor].
      unfold TreeBoot.input, TreeBoot.encode. cbn [e_prod].
      apply node.
      + apply node;[apply G,W,I|exact N0].
      + apply keep,G,J.
    - apply N.max_lub.
      + unfold TreeArena.size. cbn [TreeArena.ram]. unfold top.
        rewrite Nat2N.inj_succ. change (N.succ (size (add (add u i b) (top u) j))<=cost xs ys).
        rewrite !amount. unfold cost,Declarations.len. lia.
      + change (2<=cost xs ys). unfold cost. lia.
  Qed.
  Definition start:=load 256%nat TreeSeed.contents TreeSeed.root.
  Theorem certified xs n ys:input xs n ys ->
    TreeArena.relates (start xs n ys) (TreeImage.initial xs n ys) /\
    TreeArena.usage (start xs n ys)<=cost xs ys.
  Proof.
    exact (ready 256%nat TreeSeed.contents TreeSeed.root xs n ys eq_refl (proj1 TreeSeed.frozen) (proj2 TreeSeed.frozen)).
  Qed.
End TreeInit.
