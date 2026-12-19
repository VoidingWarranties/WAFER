(* SPDX-License-Identifier: Apache-2.0 *)
(* Open guest traces. Keep both the unfinished serializer transaction
   and the precise point reached in the sparse memory. *)
From Sable Require Export GuestProgress TreeEchoWire.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module TreeOpen.
  Local Open Scope N_scope.
  Local Opaque TreeGuardRun.restore TreeGuardRun.latch TreeGuardRun.output
    Sequential.tick PowerModel.circuit EchoGuest.reset EchoGuest.prepare.
  Import HostModule TreeBench EchoChoice TreeGuardSession.
  Local Notation live:=EchoRam.live.
  Local Notation model:=EchoRam.model.
  Local Notation reset:=TreeGuardBus.reset.
  Local Notation active:=TreeBenchCalls.active.
  Local Notation gap:=TreeBenchCalls.gap.
  Definition wire g prev a q ds ps u (m:live) code:=
    TreeGuardLink.connected (TreeEchoPort.load g) (board (active q a)) (EchoGuest.reset g prev a)
      ds (GateDialogue.history PowerModel.circuit (chip (active q a)) ps) u m code.
  Definition facts g a x st m q ds ps u b:=
    TreeBenchCalls.interlock q a /\
    exists w s r k es,
      EchoRam.paired b w /\
      TreeGuardPhase.linked u (engine a) s /\ TreePacketState.represents s r /\
      (TreeGuardTrace.turns (map TreeGuardStore.noise ds)<=k<=length ds)%nat /\
      GuestProgress.prefix_result g a x st m (chip (gap q a)) reset ps k es w r.
  Theorem circuit g prev a q ds old x st m:
    HostModule.ready g -> signature g a -> EchoReady.invocation g a st m ->
    RamPort.both EchoRam.paired prev old -> EchoGuest.prepare g old a=(x,m) ->
    GuestAccess.intact m -> TreeBenchCalls.interlock q a -> Forall TreeGuardStore.bounded ds ->
    (exists ps u b code,wire g prev a q ds ps u b code) /\
    (forall ps u b,wire g prev a q ds ps u b None -> facts g a x st m q ds ps u b).
  Proof.
    intros R E V O J K H B.
    pose proof (TreeEchoSchedule.productive _ x _ _ _ R E V) as P.
    pose proof (proj2 (proj2 (proj2 H))) as Q.
    destruct (TreeGuardFabric.behavior (EchoGuest.model g) (engine a) (x,m) _
      _ (chip (gap q a)) reset ds Routed.ground PowerInstance.edge eq_refl (run a) Q B P)
      as [[ps [u [w [code C]]]] Y].
    split.
    - unfold TreeGuardFabric.circuit in C. rewrite <-J in C.
      destruct (TreeEchoPort.reverse _ _ _ _ _ _ _ _ _ _ R O C) as [b [D _]].
      exists ps,u,b,code. exact D.
    - intros rs t b A. unfold wire in A.
      destruct (TreeEchoPort.forward _ _ _ _ _ _ _ _ _ _ R O A) as [v [D F]].
      rewrite J in D.
      destruct (Y rs t v None D) as [[|z|s out k es] [W [G L]]];
        [contradiction|destruct G as [U _];discriminate|].
      destruct G as [_ [-> T]]. destruct L as [r [Z M]].
      destruct (TreeGuardTrace.accounting _ _ _ _ _ _ _ W) as [_ N].
      rewrite map_length in N. rewrite private in M.
      split;[exact H|]. exists out,s,r,k,es.
      exact (conj F (conj T (conj Z (conj N
        (GuestProgress.extends _ _ _ _ _ _ reset _ _ _ _ _ R E V K eq_refl M))))).
  Qed.
End TreeOpen.
