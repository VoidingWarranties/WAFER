(* SPDX-License-Identifier: Apache-2.0 *)
(* Guest command and result stream with the evaluator firewall still
   in circuit. The store changes banks at the approved handoff. *)
From WAFER Require Export TreeTurns TreeEchoWire TagChoice.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Import TreeBench.
Module TreeGuest.
  Local Open Scope N_scope.
  Local Opaque TreeGuardRun.latch TreeGuardRun.output TreeGuardStore.probe TreeGuardStore.send
    GateDialogue.history PowerModel.circuit Sequential.tick TreeGuardLink.connected TreeGuardEvents.trace
    EchoGuest.reset EchoGuest.prepare EchoGuest.device TagChoice.next.
  Import TreeTurns HostModule TagChoice.
  Local Notation first:=EchoStation.first.
  Local Notation live:=EchoRam.live.
  Local Notation obs:=EchoCheck.observation.
  Inductive stream (g:guest):option live->state->list obs->state->Prop:=
    | stop prev q:opens g prev -> stream g prev q [] q
    | run prev q cmd a ds ps u m c tail last:
      permits g prev cmd a ->
      phase g prev a q ds ps u m c ->
      (tail<>[] -> next g a m c=Some (Tagged.idle g (Some m))) ->
      stream g (Some m) (advance (TreeBenchCalls.active q a) ps u) tail last ->
      stream g prev q (observe g a m c (time g prev a q ds ps)::tail) last.
  Theorem decode g prev q rs last:HostModule.ready g -> stream g prev q rs last ->
    forall original,RamPort.both EchoRam.paired prev original ->
    exists ts,TreeEchoSchedule.series g (first prev) original (board q) ts (board last) /\
      map EchoCheck.output ts=rs.
  Proof.
    intros R W. induction W as [prev q F|prev q cmd a ds ps u m c tail last A T M C IH];
      intros original B.
    - exists []. split;[constructor|reflexivity]. exact (EchoChoice.optional _ _ (proj1 (publication _ _) F)).
    - destruct (TreeTurns.decode _ _ _ _ _ _ _ _ _ _ R B T) as [z [J [<- [H P]]]].
      destruct (IH (Some (Closed.state z)) P) as [ts [Y <-]].
      destruct (EchoChoice.allowed _ _ _ _ (proj1 (launch _ _ _ _) A)) as [K L].
      exists ((a,z)::ts). split;[|exact (f_equal (fun x=>x::map EchoCheck.output ts) (eq_sym (visible _ _ _ _ _ _ _ A P H)))].
      pose proof (TreeBench.physical _ _ _ _ _ _ (proj1 T) J) as D.
      change (TreeGuardEnd.actual (EchoGuest.model g) (EchoGuest.prepare g original a)
        (board (TreeBenchCalls.active q a)) u z) in D. rewrite TreeBenchCalls.selected in D.
      eapply TreeEchoSchedule.invoke;[exact K|exact (TreeBenchCalls.request a q)|exact D| |exact Y].
      intro N. apply (proj1 (again g a m _)). apply M. now destruct ts.
  Qed.
  Theorem encode g d b original ts:HostModule.ready g -> TreeBenchCalls.fair d ->
    TreeEchoWire.sequence g b original ts -> forall i prev q last,first prev=b ->
      RamPort.both EchoRam.paired prev original ->
      TreeEchoWire.wired g d i original q ts last ->
      stream g prev q (map EchoCheck.output ts) last.
  Proof.
    intros R D E. induction E as [b original N|b original a z tail K E M C IH];
      intros i prev q last <- B W.
    - inversion W;subst. constructor. apply publication. unfold EchoChoice.mandatory.
      destruct (first prev) eqn:F;[|reflexivity].
      apply Entry.absent. now apply N.
    - inversion W as [|j o w a0 z0 v rest l H P G V];subst.
      destruct (TreeTurns.encode g prev a q _ _ _ _ R B (proj1 (D i _)) P)
        as [ps [m [X [J [A T]]]]].
      assert (Y:permits g prev (EchoChoice.key a) a).
      { apply launch. exact (EchoChoice.picked _ _ _ R K). }
      change (time g prev a q (d i (Closed.clocks z)) ps=N.of_nat (Closed.clocks z)) in T.
      rewrite map_cons. rewrite <-(visible _ _ _ _ _ _ _ Y J T).
      eapply run;[exact Y|exact X| |].
      + intro F. apply again,M. intro O. subst tail. contradiction.
      + rewrite A. exact (IH (S i) (Some m) _ _ eq_refl J V).
  Qed.
  Theorem verified g q rs last:HostModule.ready g ->
    TreeGuardPhase.clean (board q) (TreeGuardEnd.begin_at (file g)) -> stream g None q rs last ->
    exists ts,map EchoCheck.output ts=rs /\
      EchoHistory.meaning g None [] (final g) ts /\ TreeEchoSchedule.counted g ts /\
      published last (Session.released (file g) ts).
  Proof.
    intros R Q T. destruct (decode _ _ _ _ _ R T None I) as [ts [C U]].
    destruct (TreeEchoSchedule.checked _ _ _ _ R Q C) as [J [K L]].
    exists ts. split;[exact U|]. split;[exact J|]. split;[exact K|].
    intros i W. exact (TreeGuardSession.published _ _ _ L W).
  Qed.
End TreeGuest.
