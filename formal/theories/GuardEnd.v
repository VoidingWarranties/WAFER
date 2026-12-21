(* SPDX-License-Identifier: Apache-2.0 *)
(* A physical invocation does not assume an abstract packet history.
   The inputs, latches, gates, record operations, log and count
   determine one another under the external store contract. *)
From WAFER Require Export GuardEvents GuardSystem.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module GuardEnd.
  Local Open Scope N_scope.
  Local Opaque BootSource.rom BootLaunch.machine BootLaunch.loaded BootSource.store
    PowerModel.circuit Sequential.stream Sequential.tick
    GuardRun.latch GuardRun.restore GuardEvents.trace GuardFabric.circuit.
  Definition physical:=
    SiliconExecution.physical /\
    GuardFile.bytes=GuardFile.listing GuardFile.chip /\
    Aiger.valid GuardFile.chip=true.
  Theorem exact:physical.
  Proof. exact (conj SiliconExecution.checked (conj GuardFile.exact GuardFile.acyclic)). Qed.
  Section Delivery.
    Context {Y:Type} (io:Peripheral.port Y) (m:Y) (q:BitNet.frame).
    Definition actual u z:=
      exists rho es ps,Forall GuardStore.bounded es /\
        GuardFabric.circuit io m q PowerModel.circuit rho GuardBus.reset es ps
          u (Closed.state z) (Some (Closed.status z)) /\
        GuardEvents.trace io q m es (GateBoot.pins rho GuardBus.reset ps)=Some z.
    Variable t:Handoff.phase.
    Hypothesis V:GuardPhase.executing t=true.
    Hypothesis D:GuardPhase.clean q t.
    Theorem execute k z :
      Closed.run (Protection.limited (Handoff.private t) io) k m Peripheral.Idle PhysicalState.empty=Some z ->
      forall rho es,Forall GuardStore.bounded es -> (k<=GuardTrace.turns (map GuardStore.noise es))%nat ->
      exists ps u,GuardFabric.circuit io m q PowerModel.circuit rho GuardBus.reset es ps u
              (Closed.state z) (Some (Closed.status z)) /\
        GuardEvents.trace io q m es (GateBoot.pins rho GuardBus.reset ps)=Some z /\
        GuardLink.committed t u (Closed.status z).
    Proof.
      intros K rho es Q N.
      destruct (GuardFabric.exact io t m q _ rho GuardBus.reset es Routed.ground PowerInstance.edge
        eq_refl V D Q k z K N) as [ps [u [C [W R0]]]].
      exists ps,u. split;[exact C|]. split;[|exact R0].
      assert (J0:GuardStore.connections (GateBoot.pins rho GuardBus.reset ps)).
      { unfold GateBoot.pins,SiliconExecution.pins.
        rewrite (GateDialogue.reset _ rho GuardBus.reset ps Routed.ground PowerInstance.edge eq_refl).
        apply GuardStore.history. }
      exact (GuardEvents.replay _ _ V _ _ _ _ _ W ltac:(discriminate) J0 _ _ D Q eq_refl).
    Qed.
    Hypothesis live:Restriction.productive io m Peripheral.Idle PhysicalState.empty.
    Theorem total rho es:Forall GuardStore.bounded es ->
      exists ps u a c,GuardFabric.circuit io m q PowerModel.circuit rho GuardBus.reset es ps u a c.
    Proof.
      intros Q. exact (proj1 (GuardFabric.behavior io t m q _ rho GuardBus.reset es Routed.ground PowerInstance.edge
        eq_refl V D Q live)).
    Qed.
    Theorem finish u z :actual u z ->
      GuardSystem.cycle io (Handoff.private t) m z /\ GuardLink.committed t u (Closed.status z).
    Proof.
      intros [rho [es [ps [Q [C Z]]]]].
      destruct (proj2 (GuardFabric.behavior io t m q _ rho GuardBus.reset es Routed.ground
        PowerInstance.edge eq_refl V D Q live) _ _ _ _ C)
        as [out [W [R0 Y0]]].
      assert (N:out<>GuardTrace.Broken) by (intros K;rewrite K in Y0;exact Y0).
      assert (J0:GuardStore.connections (GateBoot.pins rho GuardBus.reset ps)).
      { unfold GateBoot.pins,SiliconExecution.pins.
        rewrite (GateDialogue.reset _ rho GuardBus.reset ps Routed.ground PowerInstance.edge eq_refl).
        apply GuardStore.history. }
      pose proof (GuardEvents.replay _ _ V _ _ _ _ _ W N J0 _ _ D Q eq_refl) as Y1.
      unfold GateBoot.pins,SiliconExecution.pins in Z. rewrite Z in Y1. destruct out as [|z'|];try discriminate. injection Y1 as <-.
      split;[exists rho,GuardBus.reset,ps,(map GuardStore.noise es);exact (conj eq_refl W)|exact (proj2 (proj2 R0))].
    Qed.
  End Delivery.
  Definition armed q r a u v:=GuardRun.latch (GuardRun.latch (GuardRun.latch (GuardRun.latch q r) a) u) v.
  Definition interlock q r a u v:=
    let s:=GuardRun.latch q r in let b:=GuardRun.latch s a in
    GuardPhase.held q r /\ GuardPhase.held s a /\ GuardPhase.held b u /\ GuardPhase.held (GuardRun.latch b u) v.
  Theorem candidate {hf} (h:host hf) x (s:store_record (eqtype.Equality.sort hf)) d e xs n ys:
    CatalogBytes.decode n ys=Some e -> Claims.synced s d e ->
    BootMemory.blob xs -> n<2^32 -> BootMemory.blob ys ->
    physical /\
    exists loader types,BootSource.checked loader types /\ BootLaunch.launched loader xs n ys /\
      let p:=BootLaunch.machine loader xs n ys in let io:=Driver.local_port p in
      forall q r a u v,GuardMode.cold (GuardRun.read r)=false -> GuardPhase.ready a -> GuardPhase.ready u -> GuardPhase.ready v ->
      let start:=armed q r a u v in
      interlock q r a u v /\ GuardPhase.clean start Handoff.Boot /\
      (forall rho es,Forall GuardStore.bounded es -> exists ps final t code,
        GuardFabric.circuit io (image p) start PowerModel.circuit rho GuardBus.reset es ps final t code) /\
      forall final z,actual io (image p) start final z ->
        GuardLink.committed Handoff.Boot final (Closed.status z) /\
        GuardSystem.cycle io true (image p) z /\
        GateBoot.saved loader xs n ys z /\ System.answer h x s d e xs n ys loader z /\
        (Publication.observed loader xs n ys z \/
          FailStop.refused io true (image p) Peripheral.Idle PhysicalState.empty z).
  Proof.
    intros W Q X0 B0 Y.
    destruct (GuardSystem.candidate h x s d e xs n ys W Q X0 B0 Y) as [_ [b [es [I [J0 [_ V]]]]]].
    split;[exact exact|]. exists b,es. split;[exact I|]. split;[exact J0|].
    intros p io q r a u v C A0 U0 V0 start.
    destruct (GuardPhase.boot q r a u v C A0 U0 V0) as [J1 [J2 [J3 [J4 G]]]].
    split;[exact (conj J1 (conj J2 (conj J3 J4)))|]. split;[exact G|].
    assert (D:Restriction.productive io (image p) Peripheral.Idle PhysicalState.empty).
    { exact (Restriction.local ClosedSource.E.host_instance tt _ _ _ _ _ _
        (BootLaunch.ready _ _ _ _ J0)). }
    split;[exact (total _ _ _ Handoff.Boot eq_refl G D)|]. intros final z T0.
    destruct (finish _ _ _ Handoff.Boot eq_refl G D _ _ T0) as [R0 K].
    exact (conj K (conj R0 (V z R0))).
  Qed.
  Theorem guest {hf} (h:host hf) {Y} pack unpack imports p r (io:Peripheral.port Y) x st m args addr
      q u t z: GuardPhase.executing t=true -> Handoff.private t=false -> GuardPhase.clean q t ->
    Invocation.supports h pack unpack imports p r io ->
    @Initial.ready hf imports p st m args addr r ->
    actual io (pack x m) q u z ->
    GuardLink.committed t u (Closed.status z) /\ Invocation.cycle io (pack x m) z /\
      (Behavior.outcome h io pack imports p r x st m (Initial.begin_at args addr) z \/
       FailStop.refused io false (pack x m) Peripheral.Idle PhysicalState.empty z).
  Proof.
    intros V B0 D K T0 C. pose proof (GuardSystem.productive h pack unpack _ _ _ _ x _ _ _ _ K T0) as G.
    destruct (finish _ _ _ t V D G _ _ C) as [W R0]. rewrite B0 in W.
    exact (conj R0 (proj2 (GuardSystem.guest _ _ _ _ _ _ _ x _ _ _ _ K T0) _ W)).
  Qed.
  Definition starts b:=match Binary.start b with Some _=>true|None=>false end.
  Definition begin_at b :=GuardPhase.choice true (starts b).
  Definition authorized b u:=GuardPhase.ready u /\ GuardMode.prepared (GuardRun.read u)=true /\
    GuardMode.approved (GuardRun.read u)=true /\ GuardMode.start (GuardRun.read u)=starts b.
  Lemma accept xs n ys e z b is es us q a:
    CatalogBytes.decode n ys=Some e ->
    Publication.verdict xs n ys z=Some (Compact.Prepared b is es us) ->
    GuardLink.committed Handoff.Boot q (Closed.status z) -> authorized b a ->
    GuardPhase.held q a /\ GuardPhase.clean (GuardRun.latch q a) (begin_at b).
  Proof.
    intros C V [D _] [U0 [I [W K]]].
    destruct (proj1 (Publication.exact _ _ _ _ _ _ C) V) as [_ [Y _]].
    change (Closed.status z=0) in Y. rewrite Y in D.
    pose proof (GuardPhase.prepare q a D U0 I) as Z. now rewrite W,K in Z.
  Qed.
  Lemma reject q c a :
    GuardLink.committed Handoff.Boot q c ->
    GuardPhase.ready a -> GuardMode.prepared (GuardRun.read a)=true -> GuardMode.approved (GuardRun.read a)=false ->
    GuardPhase.held q a /\ GuardPhase.clean (GuardRun.latch q a) Handoff.Aborted.
  Proof.
    intros [D _] K I W. unfold GuardPhase.exit in D. destruct (c=?0).
    - pose proof (GuardPhase.prepare q a D K I) as Z. now rewrite W in Z.
    - destruct (GuardPhase.block _ _ _ _ D K eq_refl) as [Z F0]. exact (conj F0 Z).
  Qed.
End GuardEnd.
