(* SPDX-License-Identifier: Apache-2.0 *)
(* A turn includes the handshakes and reset gaps. In particular the
   board at the beginning of the next turn is not chosen afresh. *)
From WAFER Require Export PanelBoot.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display TreeBench.
Module PanelTurn.
  Local Open Scope N_scope.
  Local Opaque TreeGuardRun.latch TreeGuardRun.output TreeGuardLink.connected
    TreeGuardEvents.trace GateDialogue.history PowerModel.circuit Sequential.tick
    EchoGuest.reset EchoGuest.prepare TagChoice.next TreeTurns.time.
  Local Notation active:=TreeBenchCalls.active.
  Local Notation advance:=TreeTurns.advance.
  Local Notation ready:=HostModule.ready.
  Definition waiting g prev q:=exists old x st,TreePending.waiting g prev q old x st.
  Lemma first g q:ready g ->
    TreeGuardPhase.clean (board q) (TreeGuardEnd.begin_at (HostModule.file g)) -> waiting g None q.
  Proof.
    intros R Q. exists None,[],(HostModule.final g).
    exact (conj I (conj I (conj (EchoHistory.initial _ R) Q))).
  Qed.
  Lemma after g prev q rs out last:ready g ->
    TreePending.chain g prev q rs out last -> waiting g prev q -> waiting g out last.
  Proof.
    intros R C [old [x [st W]]].
    destruct (TreePending.past _ _ _ _ _ _ R C _ _ _ W) as [ts [b [y [s [_ [_ K]]]]]].
    exists b,y,s. exact K.
  Qed.
  Lemma allowed g prev q cmd a:waiting g prev q -> TagChoice.permits g prev cmd a ->
    TreeBenchCalls.interlock q a.
  Proof.
    intros [old [x [st [_ [_ [_ C]]]]]] T.
    pose proof (proj1 (TagChoice.launch _ _ _ _) T) as L.
    exact (TreeBenchCalls.gap_ok _ _ _ _ _ q (proj1 (EchoChoice.allowed _ _ _ _ L)) C).
  Qed.
  Section Layout.
    Context (b:RouteScene.floor) (R:Contact.piece->Contact.piece->Prop).
    Definition guest g prev a q ds ps u m c l:=exists k h,
      Panel.commands b R q (Panel.rest a) k (active q a) /\
      Panel.blocks b R (TreeEchoPort.load g) (EchoGuest.reset g prev a)
        (active q a) ds ps h u m c /\ l=Panel.plus k (Panel.Log ps h).
    Hypothesis B:RouteScene.read b.
    Hypothesis H:Connectivity.interpretation R.
    Lemma contiguous g prev a q ds ps u m c l:guest g prev a q ds ps u m c l ->
      Panel.physical b R q l (advance (active q a) ps u).
    Proof.
      intros [k [h [D [[T _] ->]]]].
      exact (Panel.join _ _ B H _ _ _ _ _ (Panel.readout _ _ B H _ _ _ _ D) T).
    Qed.
    Lemma wire g prev a q ds ps u m c l:guest g prev a q ds ps u m c l ->
      TreeOpen.wire g prev a q ds ps u m c.
    Proof.
      intros [k [h [_ [T _]]]].
      exact (proj1 (Panel.service _ _ B H (TreeEchoPort.load g) (EchoGuest.reset g prev a)
        (active q a) ds ps u m c) (ex_intro _ h T)).
    Qed.
    Lemma encode g prev a q ds ps u m c:TreeBenchCalls.interlock q a ->
      TreeOpen.wire g prev a q ds ps u m c -> exists l,guest g prev a q ds ps u m c l.
    Proof.
      intros A W. destruct (Panel.launch _ _ B H _ _ A) as [k F].
      destruct (proj2 (Panel.service _ _ B H (TreeEchoPort.load g) (EchoGuest.reset g prev a)
        (active q a) ds ps u m c) W) as [h T].
      exists (Panel.plus k (Panel.Log ps h)),k,h. exact (conj F (conj T eq_refl)).
    Qed.
  End Layout.
End PanelTurn.
