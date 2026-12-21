(* SPDX-License-Identifier: Apache-2.0 *)
(* Each controller request commits one offer with the response
   visible to the actual guard. The callback closure and ROM are
   installed once and reused for all guest handshakes. *)
From WAFER Require Export EchoBoot EchoGuest BootRam RamLink.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module EchoPort.
  Local Open Scope N_scope.
  Local Opaque GuardStore.probe GuardStore.send GuardRun.latch GuardRun.output.
  Import HostModule.
  Definition offer header fetch addr data:=GuardBus.Offer true header fetch addr data.
  Definition request {A} (io:Peripheral.port A) m header fetch addr data:=
    GuardStore.access io (offer header fetch addr data) m (GuardPort.Pins true false 0).
  Definition service {A} (io:Peripheral.port A) m header fetch addr data:=
    let a:=request io m header fetch addr data in
    (GuardPort.state a,GuardPort.fault (GuardPort.pins a),GuardPort.word (GuardPort.pins a)).
  Theorem complete {A} (io:Peripheral.port A) m h f i v:
    let a:=request io m h f i v in
    let '(u,x,w):=service io m h f i v in
    u=GuardPort.state a /\ GuardPort.Pins true x w=GuardPort.pins a /\ w<2^64.
  Proof.
    intro a. pose proof (GuardStore.reply_bound io (offer h f i v) m
      (GuardPort.Pins true false 0) eq_refl) as W.
    assert (E:GuardPort.ready (GuardPort.pins a)=true).
    { unfold a,request,offer,GuardStore.access. cbn [GuardBus.valid GuardPort.ready andb].
      unfold GuardPort.commit. destruct (PhysicalState.bit _ _).
      - destruct (Peripheral.write _ _ _ _);reflexivity.
      - destruct (Peripheral.read _ _ _) as [[u y]|];reflexivity. }
    unfold service. fold a. split;[reflexivity|]. split;[|exact W].
    rewrite <-E at 1. destruct (GuardPort.pins a). reflexivity.
  Qed.
  Section Link.
    Context {A B} (P:A->B->Prop) (fast:Peripheral.port A) (model:Peripheral.port B)
      (H:RamPort.refines P fast model).
    Theorem transaction m s h f i v:P m s ->
      let b:=request model s h f i v in
      let '(u,x,w):=service fast m h f i v in
      P u (GuardPort.state b) /\ GuardPort.Pins true x w=GuardPort.pins b /\ w<2^64.
    Proof.
      intro K. destruct (RamLink.access _ _ _ H (offer h f i v) _ _
        (GuardPort.Pins true false 0) K) as [E [_ T]].
      destruct (complete fast m h f i v) as [_ [G W]].
      split;[exact T|]. split;[exact (eq_trans G E)|exact W].
    Qed.
  End Link.
  Record image:=Image {guest:HostModule.guest; io:Peripheral.port EchoRam.live}.
  Definition configure g:=Image g (EchoGuest.device g).
  Definition load g:=io (configure g).
  Lemma boot xs n ys m s h f i v:IndexRam.models m s ->
    let b:=request (Driver.local_port (BootLaunch.machine BootSeed.file xs n ys)) s h f i v in
    let '(u,x,w):=service BootRam.device m h f i v in
    IndexRam.models u (GuardPort.state b) /\ GuardPort.Pins true x w=GuardPort.pins b /\ w<2^64.
  Proof. exact (transaction _ _ _ (BootRam.service xs n ys) _ _ _ _ _ _). Qed.
  Lemma invoke g m s h f i v:EchoRam.paired m s ->
    let b:=request (EchoGuest.model g) s h f i v in
    let '(u,x,w):=service (load g) m h f i v in
    EchoRam.paired u (GuardPort.state b) /\ GuardPort.Pins true x w=GuardPort.pins b /\ w<2^64.
  Proof. exact (transaction _ _ _ (EchoGuest.service g) _ _ _ _ _ _). Qed.
  Theorem forward g prev old a q ds hs u t c:ready g -> RamPort.both EchoRam.paired prev old ->
    GuardLink.connected (load g) q (EchoGuest.reset g prev a) ds hs u t c ->
    exists v,GuardLink.connected (EchoGuest.model g) q (EchoGuest.prepare g old a)
      ds hs u v c /\ EchoRam.paired t v.
  Proof.
    intros R K J. exact (RamLink.forward _ _ _ (EchoGuest.service g) _ _ _ _ _ _ _
      J _ (EchoGuest.load _ _ _ _ R K)).
  Qed.
  Theorem reverse g prev old a q ds hs u v c:ready g -> RamPort.both EchoRam.paired prev old ->
    GuardLink.connected (EchoGuest.model g) q (EchoGuest.prepare g old a) ds hs u v c ->
    exists t,GuardLink.connected (load g) q (EchoGuest.reset g prev a)
      ds hs u t c /\ EchoRam.paired t v.
  Proof.
    intros R K J. exact (RamLink.reverse _ _ _ (EchoGuest.service g) _ _ _ _ _ _ _
      J _ (EchoGuest.load _ _ _ _ R K)).
  Qed.
End EchoPort.
