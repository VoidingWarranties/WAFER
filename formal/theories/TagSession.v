(* SPDX-License-Identifier: Apache-2.0 *)
(* Executable requests, gated memory transfers, stalls, command
   responses and callback events across a whole generation. *)
From WAFER Require Export TagChoice.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Import Bench.
Module TagSession.
  Local Open Scope N_scope.
  Local Opaque GuardRun.latch GuardRun.output GuardStore.probe GuardStore.send
    GateDialogue.history PowerModel.circuit Sequential.tick Tagged.trace TagCount.clocks
    EchoGuest.reset EchoGuest.prepare EchoGuest.device TagChoice.next.
  Import HostModule TagChoice.
  Local Notation first:=EchoStation.first.
  Local Notation live:=EchoRam.live.
  Local Notation obs:=EchoCheck.observation.
  Definition begin_at g prev a:=Tagged.active g a (EchoGuest.reset g prev a).
  Definition phase g prev a q ds ps u m c:=
    Tagged.trace (Tagged.tag a) (BenchCalls.active q a) (begin_at g prev a) ds ps u
      (Tagged.active g a m) (Some c).
  Definition time g prev a q ds ps:=
    TagCount.clocks (Tagged.tag a) (BenchCalls.active q a) (begin_at g prev a) ds ps.
  Inductive stream (g:guest):option live->state->list obs->state->Prop:=
    | stop prev q:opens g prev -> stream g prev q [] q
    | run prev q cmd a ds ps u m c tail last:
      permits g prev cmd a ->
      phase g prev a q ds ps u m c ->
      (tail<>[] -> next g a m c=Some (Tagged.idle g (Some m))) ->
      stream g (Some m) (TagProof.advance (BenchCalls.active q a) ps u) tail last ->
      stream g prev q (observe g a m c (time g prev a q ds ps)::tail) last.
  Lemma inject g a m out:Tagged.active g a m=Tagged.active g a out -> m=out.
  Proof.
    unfold Tagged.active,Tagged.running,Tagged.starting.
    destruct (Session.key a);intro J;injection J;now intros.
  Qed.
  Lemma turn g prev a q ds ps u m c original:ready g ->
    RamPort.both EchoRam.paired prev original -> phase g prev a q ds ps u m c ->
    exists z,play (EchoGuest.model g) (EchoGuest.prepare g original a)
       (BenchCalls.active q a) ds z (TagProof.advance (BenchCalls.active q a) ps u) /\
      Closed.status z=c /\ time g prev a q ds ps=N.of_nat (Closed.clocks z) /\
      EchoRam.paired m (Closed.state z).
  Proof.
    intros R B T. destruct (TagProof.decode _ _ _ _ _ (Tagged.guest g a)
      (EchoGuest.service g) _ _ _ _ _ _ _ _ (EchoGuest.load _ a _ _ R B) T)
      as [z [J [C [M [out [P K]]]]]].
    apply inject in K. subst out. exists z. exact (conj J (conj C (conj M P))).
  Qed.
  Theorem decode g prev q rs last:ready g -> stream g prev q rs last ->
    forall original,RamPort.both EchoRam.paired prev original ->
    exists ts,EchoSchedule.series g (first prev) original (board q) ts (board last) /\
      map EchoCheck.output ts=rs.
  Proof.
    intros R W. induction W as [prev q F|prev q cmd a ds ps u m c tail last A T M C IH];
      intros original B.
    - exists []. split;[constructor|reflexivity]. exact (EchoChoice.optional _ _ (proj1 (publication _ _) F)).
    - destruct (turn _ _ _ _ _ _ _ _ _ _ R B T) as [z [J [<- [H P]]]].
      destruct (IH (Some (Closed.state z)) P) as [ts [Y <-]].
      destruct (EchoChoice.allowed _ _ _ _ (proj1 (launch _ _ _ _) A)) as [K L].
      exists ((a,z)::ts). split;[|exact (f_equal (fun x=>x::map EchoCheck.output ts) (eq_sym (visible _ _ _ _ _ _ _ A P H)))].
      pose proof (physical _ _ _ _ _ _ (StationWire.bounded _ (proj1 T)) J) as D.
      change (GuardEnd.actual (EchoGuest.model g) (EchoGuest.prepare g original a)
        (board (BenchCalls.active q a)) u z) in D. rewrite BenchCalls.selected in D.
      eapply EchoSchedule.invoke;[exact K|exact (BenchCalls.request a q)|exact D| |exact Y].
      intro N. apply (proj1 (again g a m _)). apply M. now destruct ts.
  Qed.
  Theorem encode g d b original ts:ready g -> StationWire.regular d ->
    EchoWire.sequence g b original ts -> forall i prev q last,first prev=b ->
      RamPort.both EchoRam.paired prev original ->
      EchoWire.wired g d i original q ts last ->
      stream g prev q (map EchoCheck.output ts) last.
  Proof.
    intros R D E. induction E as [b original N|b original a z tail K E M C IH];
      intros i prev q last <- B W.
    - inversion W;subst. constructor. apply publication. unfold EchoChoice.mandatory.
      destruct (first prev) eqn:F;[|reflexivity].
      apply Entry.absent. now apply N.
    - inversion W as [|j o w a0 z0 v rest l H P G V];subst.
      destruct (TagProof.encode _ _ _ _ _ (Tagged.guest g a) (EchoGuest.service g)
        _ _ _ _ _ _ (EchoGuest.load _ a _ _ R B) (D i _) P)
        as [ps [m [X [J [A T]]]]].
      assert (Y:permits g prev (EchoChoice.key a) a).
      { apply launch. exact (EchoChoice.picked _ _ _ R K). }
      change (time g prev a q (d i (Closed.clocks z)) ps=N.of_nat (Closed.clocks z)) in T.
      rewrite map_cons. rewrite <-(visible _ _ _ _ _ _ _ Y J T).
      eapply run;[exact Y|exact X| |].
      + intro F. apply again,M. intro O. subst tail. contradiction.
      + rewrite A. exact (IH (S i) (Some m) _ _ eq_refl J V).
  Qed.
  Theorem verified g q rs last:ready g ->
    GuardPhase.clean (board q) (GuardEnd.begin_at (file g)) -> stream g None q rs last ->
    exists ts,map EchoCheck.output ts=rs /\
      EchoHistory.meaning g None [] (final g) ts /\ EchoSchedule.counted g ts /\
      published last (Session.released (file g) ts).
  Proof.
    intros R Q T. destruct (decode _ _ _ _ _ R T None I) as [ts [C U]].
    destruct (EchoSchedule.checked _ _ _ _ R Q C) as [J [K L]].
    exists ts. split;[exact U|]. split;[exact J|]. split;[exact K|].
    intros i W. exact (GuardSession.published _ _ _ L W).
  Qed.
End TagSession.
