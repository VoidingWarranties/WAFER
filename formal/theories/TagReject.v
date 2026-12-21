(* SPDX-License-Identifier: Apache-2.0 *)
(* Distinguish semantic rejection, allocation limits, circuit stops
   and monitor disagreement without observing internal boot state. *)
From WAFER Require Export TagBoot.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Import Bench.
Module TagReject.
  Local Open Scope N_scope.
  Local Opaque GuardRun.latch GuardRun.output GuardStore.probe GuardStore.send
    GateDialogue.history PowerModel.circuit Sequential.tick Tagged.trace TagCount.clocks
    BootRam.start BootSeed.file BootLaunch.machine EchoBoot.finish Publication.verdict.
  Import TagBoot.
  Definition locked v:=held v Deny /\ GuardPhase.clean (board (refused v)) Handoff.Aborted /\
    published (refused v) false.
  Definition reason t c:=if c=?0 then match Runner.prepare t with
    | Some (s,0)=>Some (Runner.failure s 0)|_=>None end
    else Some (Runner.failure t c).
  Lemma reports xs n ys m c:
    reason (Tagged.loading xs n ys m) c=
    match EchoBoot.finish xs n ys m c with
    | EchoBoot.Admit _=>None
    | other=>Some (EchoStation.reason other) end.
  Proof.
    unfold reason. destruct (N.eqb_spec c 0) as [->|F].
    - cbn [Runner.prepare Tagged.loading EchoStation.prepare]. destruct (EchoBoot.finish _ _ _ _ _)
        as [|r| |g];try reflexivity. unfold EchoStation.admit. now destruct (Entry.start _).
    - cbn [Tagged.loading Runner.failure EchoStation.failure].
      destruct (EchoBoot.finish _ _ _ _ _) as [|r| |g] eqn:H;try reflexivity.
      destruct (EchoBoot.grant _ _ _ _ _ _ H) as [_ [_ [D [us [V _]]]]].
      unfold RamRead.decision in V. rewrite D in V.
      apply Receipt.certifies in V. exact (False_rect _ (F (proj1 (proj2 V)))).
  Qed.
  Lemma rejected_code xs n ys m c r:
    reason (Tagged.loading xs n ys m) c=Some (Receipt.code r) <->
    EchoBoot.finish xs n ys m c=EchoBoot.Reject r.
  Proof.
    rewrite reports. destruct (EchoBoot.finish _ _ _ _ _) as [|x| |g];try
      (destruct r;split;discriminate). destruct x,r;cbn;split;congruence.
  Qed.
  Lemma full_code xs n ys m c:
    reason (Tagged.loading xs n ys m) c=Some 7 <-> EchoBoot.finish xs n ys m c=EchoBoot.Full.
  Proof.
    rewrite reports. destruct (EchoBoot.finish _ _ _ _ _) as [|x| |g];try destruct x;
      cbn;split;congruence.
  Qed.
  Lemma fault_code xs n ys m c:
    reason (Tagged.loading xs n ys m) c=Some 0 <-> RamRead.decision xs n ys m c=None.
  Proof.
    rewrite reports,<-(EchoBoot.corrupt _ _ _ _ _).
    destruct (EchoBoot.finish _ _ _ _ _) as [|x| |g];try destruct x;cbn;split;congruence.
  Qed.
  Definition complete xs n ys a ds ps u t c z p:=
    BenchBoot.complete xs n ys (elapsed xs n ys a ds ps) p a ds z (stopped a ps u) /\
    Closed.status z=c /\ locked (stopped a ps u) /\
    exists m,IndexRam.models m (Closed.state z) /\ t=Tagged.loading xs n ys m.
  Theorem rejected xs n ys a ds ps u t c r:
    size xs n ys -> attempt xs n ys a ds ps u t (Some c) ->
    reason t c=Some (Receipt.code r) ->
    c=1 /\ exists z e,complete xs n ys a ds ps u t c z (Compact.Rejected r) /\
      CatalogBytes.decode n ys=Some e /\
      Publication.completed BootSeed.file xs n ys z [AI_trap] /\
      Install.rejected EchoHost.service (HostCatalog.store e) (HostCatalog.directory e) Receipt.cap xs r /\
      Publication.commit (HostCatalog.store e) (HostCatalog.directory e) xs n ys z=HostCatalog.store e.
  Proof.
    intros S0 A L. destruct (decode _ _ _ _ _ _ _ _ _ S0 A) as [z [m [F [W [C [M ->]]]]]].
    apply rejected_code in L. destruct (EchoBoot.reject _ _ _ _ _ _ L) as [U [e [D _]]].
    pose proof (RamRead.verdict _ _ _ _ _ M:RamRead.decision xs n ys m (Closed.status z)=
      Publication.verdict xs n ys z) as V. rewrite C,U in V. symmetry in V.
    destruct S0 as [X [N Y]].
    destruct (Bench.semantics _ _ _ _ _ _ _ _ X Y (checked _ _ _ X N Y)
      (StationWire.bounded _ (proj1 A)) W V) as [B O].
    destruct (Publication.rejected EchoHost.service [] _ _ _ _ _ _ D
      (HostCatalog.agreement _) _ _ _ O V) as [J [K [_ I]]].
    split.
    - rewrite <-C. exact (proj1 (proj2 (proj1 (Publication.exact _ _ _ _ _ _ D) V))).
    - exists z,e. split;[|exact (conj D (conj J (conj K I)))].
      split;[exact (conj GuardEnd.exact (conj F (conj W (conj B (conj O V)))))|].
      split;[exact C|]. split;[exact (denial _ _ _ _ _ _ _ W)|]. now exists m.
  Qed.
  Theorem full xs n ys a ds ps u t c:
    size xs n ys -> attempt xs n ys a ds ps u t (Some c) ->
    reason t c=Some 7 ->
    c=0 /\ exists z e b is es us vs,complete xs n ys a ds ps u t c z (Compact.Prepared b is es us) /\
      CatalogBytes.decode n ys=Some e /\ HostLink.installed e xs b is es vs /\
      HostFit.room (HostCatalog.contents e) xs b is vs=false.
  Proof.
    intros S0 A L. destruct (decode _ _ _ _ _ _ _ _ _ S0 A) as [z [m [F [W [C [M ->]]]]]].
    apply full_code in L.
    destruct (EchoBoot.full _ _ _ _ _ L) as [e [b [is [es [us [vs [D [U G]]]]]]]].
    pose proof (RamRead.verdict _ _ _ _ _ M:RamRead.decision xs n ys m (Closed.status z)=
      Publication.verdict xs n ys z) as V. rewrite C,U in V. symmetry in V.
    destruct S0 as [X [N Y]].
    destruct (Bench.semantics _ _ _ _ _ _ _ _ X Y (checked _ _ _ X N Y)
      (StationWire.bounded _ (proj1 A)) W V) as [B O].
    split.
    - rewrite <-C. exact (proj1 (proj2 (proj1 (Publication.exact _ _ _ _ _ _ D) V))).
    - exists z,e,b,is,es,us,vs. split;[|exact (conj D G)].
      split;[exact (conj GuardEnd.exact (conj F (conj W (conj B (conj O V)))))|].
      split;[exact C|]. split;[exact (denial _ _ _ _ _ _ _ W)|]. now exists m.
  Qed.
  Theorem disagreement xs n ys a ds ps u t c:
    size xs n ys -> attempt xs n ys a ds ps u t (Some c) ->
    reason t c=Some 0 ->
    locked (stopped a ps u) /\ exists z,
      BootReplay.finished xs n ys (elapsed xs n ys a ds ps) z /\
      loaded a ds xs n ys z (stopped a ps u) /\ Closed.status z=c /\
      Watchdog.evidence xs n ys z /\ Publication.verdict xs n ys z=None /\
      Watchdog.decide xs n ys (Some z)=
        if c=?10 then Watchdog.ProtectionFault else
        if c=?9 then Watchdog.StackLimit else Watchdog.Disagreement.
  Proof.
    intros S0 A L. destruct (decode _ _ _ _ _ _ _ _ _ S0 A) as [z [m [F [W [C [M ->]]]]]].
    apply fault_code in L.
    pose proof (RamRead.verdict _ _ _ _ _ M:RamRead.decision xs n ys m (Closed.status z)=
      Publication.verdict xs n ys z) as V. rewrite C,L in V. symmetry in V.
    destruct S0 as [X [N Y]].
    pose proof (Bench.actual _ _ _ _ _ _ _ (StationWire.bounded _ (proj1 A)) W) as U.
    destruct (GuardEnd.finish _ _ _ Handoff.Boot eq_refl (Watchdog.booted a)
        (Watchdog.active _ _ _ X N Y) _ _ U) as [T _].
    split;[exact (denial _ _ _ _ _ _ _ W)|]. exists z.
    split;[exact F|]. split;[exact W|]. split;[exact C|].
    split;[exact (Watchdog.classified _ _ _ X N Y z T)|]. split;[exact V|].
    unfold Watchdog.decide. now rewrite V,C.
  Qed.
  Theorem isolation xs n ys a ds ps u t c:size xs n ys ->
    attempt xs n ys a ds ps u t c ->
    exists m s,t=Tagged.loading xs n ys m /\ IndexRam.models m s /\
      Watchdog.saved xs n ys s /\
      (c=None -> Window.stopped (stopped a ps u)).
  Proof.
    intros [X [N Y]] A.
    destruct (proj1 (Tagged.record _ _ _ (Tagged.boot xs n ys)
       (BootRam.start xs n ys) _ _ _ _ _ _) A) as [L [m [K F]]].
    pose proof (BootRam.initial _ _ _ X N Y) as R.
    destruct (RamLink.forward _ _ _ (BootRam.service xs n ys) _ _ _ _ _ _ _ K _ R)
      as [s [J M]].
    destruct (Watchdog.checked_window _ _ _ X N Y a ds (StationWire.bounded _ L)
      ps u s c J) as [S0 W].
    exists m,s. split;[exact F|]. split;[exact M|]. split;[exact S0|]. intros ->.
    destruct (Window.result _ _ _ _ _) as [z|];[discriminate (proj1 W)|exact (proj1 (proj2 W))].
  Qed.
End TagReject.
