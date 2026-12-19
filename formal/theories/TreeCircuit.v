(* SPDX-License-Identifier: Apache-2.0 *)
(* A raw connected pin trace may end in the middle of a transfer.
   Once it carries an exit code, that code and the resulting private
   store have a unique interpretation. No supplied packet log or
   bound on the number of executed instructions is needed. *)
From Sable Require Export TreeReset TreeStage TreeGuardEvents.
From Coq Require Import List NArith Bool Lia.
Import ListNotations.
Module TreeCircuit.
  Local Open Scope N_scope.
  Local Opaque TreeImage.firmware TreeBoot.program Request.prepare TreeBus.memory
    TreeBus.model Closed.run PowerModel.circuit Sequential.stream Sequential.tick
    TreeGuardRun.latch TreeGuardRun.restore TreeGuardEvents.trace.
  Local Notation io:=TreeBus.memory.
  Local Notation net:=PowerModel.circuit.
  Local Notation idle:=Peripheral.Idle.
  Local Notation cold:=TreeGuardBus.reset.
  Local Notation t:=Handoff.Boot.
  Definition result (m:TreeBus.slots*TreeStore.store) c:={|Closed.state:=m;Closed.status:=c;Closed.log:=[];Closed.clocks:=O|}.
  Definition observed xs n ys m c:=TreeStage.finish xs n ys (result m c).
  Section Attempt.
    Context (xs:list N) (n:N) (ys:list N)
      (q:BitNet.frame) (rho:Valuation.t) (es:list TreeGuardStore.pulse).
    Local Notation m:=(TreeDelivery.start xs n ys).
    Local Notation h:=(GateDialogue.history net (Sequential.tick net rho cold)).
    Definition connected:=TreeGuardFabric.circuit io m q net rho cold es.
    Hypothesis D:TreeGuardPhase.clean q t.
    Hypothesis B:Forall TreeGuardStore.bounded es.
    Theorem behavior:(exists ps u a code,connected ps u a code) /\
      forall ps u a code,connected ps u a code ->
      exists out,TreeGuardFabric.protocol io t m net rho cold es ps out /\
        TreeGuardLink.result t u a code out /\
        TreeGuardTrace.means io true m idle (h ps) out.
    Proof.
      exact (TreeGuardFabric.behavior io t m q net rho cold es Routed.ground PowerInstance.edge
        eq_refl eq_refl D B (TreeReset.ready xs n ys)).
    Qed.
    Theorem decode ps u a c:connected ps u a (Some c) ->
      TreeGuardLink.committed t u c /\ c=0 /\
      exists z, TreeGuardEvents.trace io q m es (h ps)=Some z /\
        a=Closed.state z /\ c=Closed.status z /\
        TreeDelivery.outcome z (Request.prepare (xs,n,ys)) /\
        TreeStage.decision xs n ys (observed xs n ys a c).
    Proof.
      intro C. destruct (proj2 behavior ps u a _ C) as [[|z|] [W [R Y]]];
        [contradiction| |destruct R as [R _];discriminate].
      destruct R as [E [A K]]. injection E as ->.
      destruct (TreeDelivery.complete xs n ys) as [_ [_ [_ [_ [i [v [_ [_ [_ [O0 P]]]]]]]]]].
      pose proof (proj1 (P rho cold eq_refl) _ _ Y) as L. subst v.
      assert (J:TreeGuardStore.connections (h ps)).
      { rewrite (GateDialogue.reset _ rho cold ps Routed.ground PowerInstance.edge eq_refl).
        apply TreeGuardStore.history. }
      pose proof (TreeGuardEvents.replay io t eq_refl _ _ _ _ _ W ltac:(discriminate) J _ _ D B eq_refl) as H.
      split;[exact K|]. split;[exact (proj1 O0)|].
      exists z. subst a. split;[exact H|]. split;[reflexivity|]. split;[reflexivity|].
      split;[exact O0|]. exact (proj1 (TreeStage.total _ _ _ _ O0)).
    Qed.
    Lemma unique ps u a c rs v b d:connected ps u a c -> connected rs v b d ->
      ps=rs /\ u=v /\ a=b /\ c=d.
    Proof.
      exact (TreeGuardFabric.unique io m q net rho cold es Routed.ground PowerInstance.edge
        eq_refl ps u a c rs v b d).
    Qed.
    Lemma service k z:Closed.run TreeBus.model k m idle PhysicalState.empty=Some z ->
      (k<=TreeGuardTrace.turns (map TreeGuardStore.noise es))%nat ->
      exists ps u,connected ps u (Closed.state z) (Some (Closed.status z)).
    Proof.
      intros F N. destruct (TreeGuardFabric.exact io t m q net rho cold es
        Routed.ground PowerInstance.edge eq_refl eq_refl D B k z F N)
        as [ps [u [C _]]]. exists ps,u. exact C.
    Qed.
    Definition produced v:=exists ps u a c,connected ps u a (Some c) /\
      observed xs n ys a c=v.
    Theorem iff_decision k z:Closed.run TreeBus.model k m idle PhysicalState.empty=Some z ->
      (k<=TreeGuardTrace.turns (map TreeGuardStore.noise es))%nat ->
      forall v,produced v <-> TreeStage.decision xs n ys v.
    Proof.
      intros F N v. split.
      - intros [ps [u [a [c [C <-]]]]].
        destruct (decode _ _ _ _ C) as [_ [_ [w [_ [_ [_ [_ H]]]]]]]. exact H.
      - intro J. destruct (service _ _ F N) as [ps [u C]].
        exists ps,u,(Closed.state z),(Closed.status z). split;[exact C|].
        exact (proj2 (TreeStage.classified xs n ys z v (TreeDelivery.decided _ _ _ _ _ F)) J).
    Qed.
  End Attempt.
  Theorem finish xs n ys:exists count,
    forall q rho es,TreeGuardPhase.clean q t -> Forall TreeGuardStore.bounded es ->
    (TreeDelivery.cycles count<=TreeGuardTrace.turns (map TreeGuardStore.noise es))%nat ->
    (forall v,produced xs n ys q rho es v <-> TreeStage.decision xs n ys v) /\
    (forall ps u a code,connected xs n ys q rho es ps u a code ->
      code=Some 0 /\ TreeStage.decision xs n ys (observed xs n ys a 0)).
  Proof.
    destruct (TreeDelivery.complete xs n ys) as [_ [_ [_ [_ [i [z [_ [E [_ [O0 _]]]]]]]]]].
    exists i. intros q rho es D B N.
    split;[exact (iff_decision _ _ _ _ _ _ D B _ _ E N)|].
    destruct (service _ _ _ _ rho _ D B _ _ E N) as [ps [u C]].
    intros rs v b code K.
    destruct (unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ K C) as [_ [_ [_ H]]].
    rewrite H,(proj1 O0) in K |- *. split;[reflexivity|].
    destruct (decode _ _ _ _ _ _ D B _ _ _ _ K)
      as [_ [_ [w [_ [_ [_ [_ J]]]]]]]. exact J.
  Qed.
End TreeCircuit.
