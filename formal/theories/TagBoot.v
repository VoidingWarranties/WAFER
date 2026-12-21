(* SPDX-License-Identifier: Apache-2.0 *)
(* The executable controller at the start of a generation. Its
   handoff consumes the specific record image left by the running ROM. *)
From WAFER Require Export TagSession.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Import Bench.
Module TagBoot.
  Local Open Scope N_scope.
  Local Opaque GuardRun.latch GuardRun.output GuardStore.probe GuardStore.send
    GateDialogue.history PowerModel.circuit Sequential.tick Tagged.trace TagCount.clocks
    BootRam.device BootRam.start BootSource.rom BootSeed.file BootLaunch.machine
    GuardLink.connected GuardEvents.trace Closed.run EchoBoot.finish.
  Definition entry xs n ys:=Runner.initial xs (Some (n,ys)).
  Definition attempt xs n ys a ds ps u t c:=
    Tagged.trace 0 (armed a) (entry xs n ys) ds ps u t c.
  Definition elapsed xs n ys a ds ps:=
    TagCount.clocks 0 (armed a) (entry xs n ys) ds ps.
  Definition stopped a ps u:=TagProof.advance (armed a) ps u.
  Definition size xs n ys:=BootMemory.blob xs /\ n<2^32 /\ BootMemory.blob ys.
  Theorem decode xs n ys a ds ps u t c:size xs n ys ->
    attempt xs n ys a ds ps u t (Some c) ->
    exists z m,BootReplay.finished xs n ys (elapsed xs n ys a ds ps) z /\
      loaded a ds xs n ys z (stopped a ps u) /\ Closed.status z=c /\
      IndexRam.models m (Closed.state z) /\ t=Tagged.loading xs n ys m.
  Proof.
    intros [X [N Y]] T.
    destruct (proj1 (Tagged.record _ _ _ (Tagged.boot xs n ys)
       (BootRam.start xs n ys) _ _ _ _ _ _) T) as [L [m [K F]]].
    pose proof (BootRam.initial _ _ _ X N Y) as R.
    destruct (RamLink.forward _ _ _ (BootRam.service xs n ys) _ _ _ _ _ _ _ K _ R)
      as [s [J M]].
    destruct (RamTurns.trace _ _ _ _ _ _ _ _ J) as [z [G [V U]]]. subst s.
    pose proof (TagCount.elapsed _ _ _ _ _ (Tagged.boot xs n ys) (BootRam.service xs n ys)
      _ _ _ _ _ _ R L G) as H.
    assert (D:elapsed xs n ys a ds ps=N.of_nat (Closed.clocks z)) by exact (f_equal N.of_nat H).
    destruct (Window.finish (port xs n ys) (input xs n ys) Handoff.Boot (stage a) ds eq_refl
      (Watchdog.booted a) (StationWire.bounded _ L) (Watchdog.active _ _ _ X N Y)
      ps u _ _ z J G) as [_ [_ [_ [E [P C]]]]].
    exists z,m. split.
    - unfold BootReplay.finished. rewrite D,Nat2N.id. exact (conj E eq_refl).
    - exact (conj (conj (Bench.boot a) (conj P C)) (conj V (conj M F))).
  Qed.
  Theorem encode xs n ys a ds z v:size xs n ys ->
    Forall StationWire.normal ds -> loaded a ds xs n ys z v ->
    exists ps m,attempt xs n ys a ds ps (board v) (Tagged.loading xs n ys m)
      (Some (Closed.status z)) /\ IndexRam.models m (Closed.state z) /\
      stopped a ps (board v)=v /\ elapsed xs n ys a ds ps=N.of_nat (Closed.clocks z).
  Proof.
    intros [X [N Y]] L [_ [P _]].
    exact (TagProof.encode _ _ _ _ _ (Tagged.boot xs n ys) (BootRam.service xs n ys)
      _ _ _ _ _ _ (BootRam.initial _ _ _ X N Y) L P).
  Qed.
  Theorem grant xs n ys m g:
    Runner.prepare (Tagged.loading xs n ys m)=TagChoice.admit g <->
    EchoBoot.finish xs n ys m 0=EchoBoot.Admit g.
  Proof.
    split.
    - unfold TagChoice.admit,EchoStation.admit.
      cbn [Tagged.loading Runner.prepare EchoStation.prepare].
      destruct (EchoBoot.finish _ _ _ _ _) as [|r| |v];try
        (destruct (Entry.start _);discriminate).
      unfold EchoStation.admit.
      destruct (Entry.start _),(Entry.start (HostModule.file g));intro H;try discriminate;
      apply (f_equal (fun w=>match w with
        | Some (Runner.Hosted (EchoStation.Starting p _),_)
        | Some (Runner.Hosted (EchoStation.Configured p),_)=>EchoPort.guest p
        | _=>g end)) in H;now rewrite (H:v=g).
    - intro H. unfold TagChoice.admit. cbn [Tagged.loading Runner.prepare EchoStation.prepare].
      now rewrite H.
  Qed.
  Import HostModule.
  Local Opaque Publication.verdict Install.run Instantiate.built Instantiate.after.
  Definition witness xs n ys a ds ps:=RapidBoot.Input xs n ys (elapsed xs n ys a ds ps) 1.
  Theorem issue xs n ys a ds ps u t g:
    size xs n ys -> attempt xs n ys a ds ps u t (Some 0) ->
    Runner.prepare t=TagChoice.admit g ->
    let e:=witness xs n ys a ds ps in
    exists z us,EchoProof.input e g us /\ EchoProof.issued e g us a ds z (stopped a ps u).
  Proof.
    intros S0 A L e.
    destruct (decode _ _ _ _ _ _ _ _ _ S0 A) as [z [m [F [W [C [M T]]]]]]. subst t.
    destruct (EchoBoot.grant _ _ _ _ _ _ (proj1 (grant _ _ _ _ _) L))
      as [R [X [D [us [U [K I]]]]]].
    pose proof (RamRead.verdict _ _ _ _ _ M:RamRead.decision xs n ys m (Closed.status z)=
      Publication.verdict xs n ys z) as V. rewrite C,U in V. symmetry in V.
    destruct S0 as [P [N Y]].
    destruct (Bench.semantics _ _ _ _ _ _ _ _ P Y (checked _ _ _ P N Y)
      (StationWire.bounded _ (proj1 A)) W V) as [B O].
    destruct (Publication.prepared EchoHost.service [] _ _ _ _ _ _ D
      (HostCatalog.agreement _) _ _ _ _ _ _ O V) as [J [_ [_ [vs H]]]].
    pose proof (proj1 (proj2 H)) as Q. change (HostLink.installed (env g) xs (file g)
      (imports g) (exports g) vs) in Q.
    pose proof (accepted _ R) as Z. unfold valid,HostLink.installed in Z. rewrite X in Z.
    unfold HostLink.installed in Q. rewrite Z in Q. inversion Q;subst vs.
    exists z,us. split;[exact (conj R (conj X (conj D (conj K I))))|].
    split;[exact (conj GuardEnd.exact (conj F (conj W (conj B (conj O V)))))|].
    split;[exact J|]. split;[exact H|].
    exact (GuardEnd.accept _ _ _ _ _ _ _ _ _ _ _ D V (proj2 (proj2 W)) (allowed _ (file g))).
  Qed.
End TagBoot.
