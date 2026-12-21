(* SPDX-License-Identifier: Apache-2.0 *)
(* The board check and the general implementation theorem choose the
   same floor, VDD contacts and switch implementations. *)
From WAFER Require Export ReleaseProof BoardImage.
From Coq Require Import List NArith Bool Lia.
Import ListNotations.
Module BoardScope.
  Local Open Scope N_scope.
  Local Opaque PowerModel.circuit BoardImage.samples BoardReplay.mask
    PanelSystem.session TreeProfile.input Contact.possible.
  Definition fetched x:=N.testbit (BoardReplay.mask BoardImage.samples) x=true.
  Theorem exact x:x<256 -> (fetched x <-> Choice.admitted_byte x=true).
  Proof.
    intro L. unfold fetched. now rewrite (BoardReplay.opcodes _ BoardImage.fetched x L),
      (Choice.precise _ L).
  Qed.
  Theorem classified x:x<256 -> (fetched x <->
    In x Primitive.control \/ exists f,Primitive.identify x=Some f).
  Proof.
    intro L. rewrite (exact _ L),(Primitive.complete _ L). unfold Primitive.simple.
    assert (K:existsb (N.eqb x) Primitive.control=true <-> In x Primitive.control).
    { rewrite existsb_exists. split.
      - intros [y [P E]]. apply N.eqb_eq in E. now subst y.
      - intro P. exists x. now rewrite N.eqb_refl. }
    assert (T:forallb Choice.admitted_byte Primitive.control=true) by (vm_compute;reflexivity).
    rewrite forallb_forall in T. rewrite <-K.
    destruct (existsb _ _) eqn:C.
    - apply existsb_exists in C as [y [P D]]. apply N.eqb_eq in D. subst y.
      rewrite (T x P). split;[left|];reflexivity.
    - cbn [negb]. rewrite andb_true_r. split;[now right|intros [D|D];[discriminate|exact D]].
  Qed.
  Theorem arithmetic x:69<=x<=191 ->
    fetched x /\ exists d,NumericCatalog.lookup x=Some d /\
      ArithmeticRow.covers x d /\ (ArithmeticRow.limit d<=NumericCatalog.bound d)%nat.
  Proof.
    intro L. destruct (proj2 (NumericCatalog.range _) L) as [d D].
    split.
    - apply (proj2 (exact x ltac:(lia))). rewrite <-(Choice.precise x ltac:(lia)).
      rewrite (proj2 (NumericCatalog.decode x ltac:(lia)) (ex_intro _ d D)). reflexivity.
    - exists d. exact (conj D (NumericCatalog.sound _ _ D)).
  Qed.
  Definition code o:=let c:=EchoCheck.status o in
    (c<=7 \/ c=9) /\ c<>8 /\ c<>10.
  Theorem admitted b R xs n ys s es g rs last l:
    RouteScene.read b -> Connectivity.interpretation R -> TreeProfile.input xs n ys ->
    PanelSystem.session b R xs n ys s es g rs last l -> Forall code rs.
  Proof.
    intros B H I S0.
    destruct (PanelSystem.sound _ _ _ _ _ B H I _ _ _ _ _ _ S0) as [_ [_ [F _]]].
    apply Forall_forall. intros o K. rewrite Forall_forall in F. specialize (F o K).
    unfold code. unfold TreeEffects.allowed in F. clear -F. lia.
  Qed.
  Definition checked b R:=ReleaseProof.implements b R /\ BoardReplay.covers b R BoardImage.samples.
  Theorem release:TreeGuardEnd.physical /\ EndToEnd.firmware /\
    exists b,MetalProof.package b /\
      checked b (fun p q=>Contact.possible p q=true) /\
      forall R,Connectivity.interpretation R -> checked b R.
  Proof.
    destruct ReleaseProof.wafer as [G [F [b [M [_ T]]]]].
    assert (K:forall R,Connectivity.interpretation R -> checked b R).
    { intros R H. exact (conj (T _ H) (BoardReplay.metal _ _ _ (proj1 M) H BoardImage.outputs)). }
    split;[exact G|]. split;[exact F|]. exists b.
    exact (conj M (conj (K _ Connectivity.possible_interpretation) K)).
  Qed.
End BoardScope.
