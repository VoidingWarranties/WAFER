(* SPDX-License-Identifier: Apache-2.0 *)
(* Read only the root left by the evaluator. The cache is also used
   for the final walk so each pointer dereference is logarithmic. *)
From Sable Require Export TreeFast TreeBoard.
From Coq Require Import List NArith PeanoNat Bool Lia.
Import ListNotations.
Module TreeFinish.
  Import Sapling TreeFast.
  Local Open Scope N_scope.
  Fixpoint visit n m i:tree:=match n with
    | O=>T
    | S k=>if Nat.eqb i O then T else let p:=TreeCache.read m i in
        P (visit k m (fst p)) (visit k m (snd p)) end.
  Lemma same n m h:TreeCache.indexed m h ->
    forall i,visit n m i=TreeRead.visit n h i.
  Proof.
    intros [A [B C]]. induction n as [|n IH];intro i;[reflexivity|].
    cbn [visit TreeRead.visit]. now rewrite C,!IH.
  Qed.
  Definition restore a:=
    let n:=Nat.pred (TreeCache.next (mem a)) in
    TreeStore.Store (map (visit n (mem a)) (data a)) (words a).
  Theorem exact a b:indexed a b ->restore a=TreeRead.restore b.
  Proof.
    intros [K [D [W _]]]. unfold restore,TreeRead.restore.
    rewrite D,W,(proj1 (proj2 K)). f_equal. apply map_ext. apply same,K.
  Qed.
  Definition observed xs n ys (p:TreeBus.slots*state) c:=
    if (c=?0) && (TreeBus.x0 (fst p)=?0) then
      match TreeStage.output (restore (snd p)) with
      | Some ws=>TreeStage.decide xs n ys ws
      | None=>TreeStage.Fault end
    else TreeStage.Fault.
  Theorem consistent xs n ys a b c:relate a b ->
    observed xs n ys a c=TreeBoard.observed xs n ys b c.
  Proof.
    intros [H K]. unfold observed. rewrite H,(exact _ _ K). reflexivity.
  Qed.
End TreeFinish.
