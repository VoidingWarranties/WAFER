(* SPDX-License-Identifier: Apache-2.0 *)
(* Reconstruct guest exchanges and their active clock counts directly
   from the store offers and the powered pin histories. *)
From WAFER Require Export TreeBenchCalls TreeEchoPort.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module TreeTurns.
  Import TreeBench HostModule.
  Local Open Scope N_scope.
  Local Opaque TreeGuardStore.back TreeGuardStore.store TreeGuardStore.update TreeGuardEvents.events
    TreeGuardEvents.wait PowerModel.circuit Sequential.tick TreeGuardRun.latch
    GateDialogue.history TreeGuardRun.restore TreeBench.pins.
  Theorem trace {A} (io:Peripheral.port A) q m ds hs u out c:
    TreeGuardLink.connected io q m ds hs u out (Some c) ->
    exists z,TreeGuardEvents.trace io q m ds hs=Some z /\ Closed.status z=c /\ Closed.state z=out.
  Proof.
    revert q m hs. induction ds as [|d ds IH];intros q m [|[p w] hs];cbn [TreeGuardLink.connected];
      try contradiction;[intros [_ [_ F]];discriminate|].
    cbn [TreeGuardEvents.trace]. intros [_ T]. destruct (TreeGuardPort.halted _).
    - destruct T as [-> [_ [<- H]]]. injection H as ->. eexists. now repeat split.
    - destruct (IH _ _ _ T) as [z [G [V E]]]. rewrite G. destruct (TreeGuardEvents.wait _ _ _);
        eexists;split;[reflexivity| |reflexivity|];exact (conj V E).
  Qed.
  Theorem same {A B} (P:A->B->Prop) fast model (H:RamPort.refines P fast model)
    q m s ds hs y z:P m s ->
    TreeGuardEvents.trace fast q m ds hs=Some y ->
    TreeGuardEvents.trace model q s ds hs=Some z -> Closed.clocks y=Closed.clocks z.
  Proof.
    revert q m s hs y z. induction ds as [|e ds IH];intros q m s [|[p w] hs] y z R V W;
      cbn [TreeGuardEvents.trace] in V,W;try discriminate.
    destruct (TreeGuardPort.halted _);[injection V as <-;injection W as <-;reflexivity|].
    destruct (TreeRamLink.edge _ _ _ H q _ _ e w R) as [_ [E K]].
    rewrite E in V. pose proof (fun y z=>IH (TreeGuardStore.update model q s e w) _ _ hs y z K) as L.
    destruct (TreeGuardEvents.wait q e w);[exact (L _ _ V W)|].
    destruct (TreeGuardEvents.trace fast _ _ ds hs) as [f|],
      (TreeGuardEvents.trace model _ _ ds hs) as [g|];try discriminate.
    injection V as <-. injection W as <-. exact (f_equal S (L f g eq_refl eq_refl)).
  Qed.
  Local Opaque TreeGuardEvents.trace TreeGuardLink.connected EchoGuest.reset EchoGuest.prepare.
  Definition advance q ps u:=State (fold_left tick ps (chip q)) u.
  Definition phase g prev a q ds ps u m c:=
    let start:=TreeBenchCalls.active q a in
    Forall TreeGuardStore.bounded ds /\
    TreeGuardLink.connected (TreeEchoPort.load g) (board start) (EchoGuest.reset g prev a)
      ds (GateDialogue.history PowerModel.circuit (chip start) ps) u m (Some c).
  Definition time g prev a q ds ps:=
    let start:=TreeBenchCalls.active q a in
    match TreeGuardEvents.trace (TreeEchoPort.load g) (board start) (EchoGuest.reset g prev a)
       ds (GateDialogue.history PowerModel.circuit (chip start) ps) with
    | Some y=>N.of_nat (Closed.clocks y)
    | None=>0 end.
  Theorem decode g prev a q ds ps u m c original:HostModule.ready g ->
    RamPort.both EchoRam.paired prev original -> phase g prev a q ds ps u m c ->
    exists z,play (EchoGuest.model g) (EchoGuest.prepare g original a)
       (TreeBenchCalls.active q a) ds z (advance (TreeBenchCalls.active q a) ps u) /\
      Closed.status z=c /\ time g prev a q ds ps=N.of_nat (Closed.clocks z) /\
      EchoRam.paired m (Closed.state z).
  Proof.
    intros R B [_ X]. destruct (TreeEchoPort.forward _ _ _ _ _ _ _ _ _ _ R B X) as [v [J P]].
    destruct (trace _ _ _ _ _ _ _ _ J) as [z [G [V U]]]. subst v.
    destruct (trace _ _ _ _ _ _ _ _ X) as [y [W _]].
    exists z. split.
    - exists ps. cbn [advance board chip]. now rewrite V.
    - split;[exact V|]. split;[|exact P].
      unfold time. rewrite W. exact (f_equal N.of_nat (same _ _ _ (EchoGuest.service g)
        _ _ _ _ _ _ _ (EchoGuest.load _ _ _ _ R B) W G)).
  Qed.
  Theorem encode g prev a q ds z v original:HostModule.ready g ->
    RamPort.both EchoRam.paired prev original -> Forall TreeGuardStore.bounded ds ->
    play (EchoGuest.model g) (EchoGuest.prepare g original a) (TreeBenchCalls.active q a) ds z v ->
    exists ps m,phase g prev a q ds ps (board v) m (Closed.status z) /\
      EchoRam.paired m (Closed.state z) /\ advance (TreeBenchCalls.active q a) ps (board v)=v /\
      time g prev a q ds ps=N.of_nat (Closed.clocks z).
  Proof.
    intros R B L [ps [J [G D]]].
    destruct (TreeEchoPort.reverse _ _ _ _ _ _ _ _ _ _ R B J) as [m [X P]].
    destruct (trace _ _ _ _ _ _ _ _ X) as [y [W _]].
    exists ps,m. split;[exact (conj L X)|]. split;[exact P|]. split.
    - unfold advance. rewrite <-D. now destruct v.
    - unfold time. rewrite W. exact (f_equal N.of_nat (same _ _ _ (EchoGuest.service g)
        _ _ _ _ _ _ _ (EchoGuest.load _ _ _ _ R B) W G)).
  Qed.
End TreeTurns.
