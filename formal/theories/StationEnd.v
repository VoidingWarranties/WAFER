(* SPDX-License-Identifier: Apache-2.0 *)
(* From raw bytes, discrete guard and gate histories, persistent record
   storage and the extracted supervisor to a stateful series of Wasm
   invocations. Successful runs require no oracle for decoded modules,
   initialized images, transactions, entry addresses, or fuel counts. *)
From Sable Require Export RamTurns RamRig GlobalRead.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Import Bench.
Module StationEnd.
  Local Open Scope N_scope.
  Local Opaque PowerModel.circuit Sequential.tick GuardRun.latch GuardRun.restore GuardRun.output
    GateDialogue.history Bench.pins Bench.tick GuardLink.connected Window.result BootSeed.file
    Station.predict Compact.predict BootRam.layout BootRam.start BootLaunch.machine.
  Local Notation h:=ClosedSource.E.host_instance.
  Local Notation seed:=empty_store_record.
  Local Notation y:=Snapshot.store.
  Local Notation turn:=(Session.request*Closed.result y)%type.
  Definition grant xs m:=Station.finish xs (Station.Bank BootRam.layout m) 0.
  Local Notation b:=BenchDemo.file.
  Local Notation es:=BenchDemo.exports.
  Local Notation k:=Closed.clocks.
  Definition issued xs q ds z v:=BenchBoot.local xs (N.of_nat (k z)) (b xs) (es xs) q ds z v.
  Lemma recognized xs m f ts:
    Station.predict xs (Station.Bank BootRam.layout m) 0=Some (Compact.Prepared f [] ts []) ->
    RamRig.decide xs 0 [] m (Some 0)=Watchdog.Certified (Compact.Prepared f [] ts []).
  Proof.
    intro P. unfold RamRig.decide. change (RamRead.decision xs 0 [] m 0=Some (Compact.Prepared f [] ts [])) in P.
    now rewrite P.
  Qed.
  Lemma extract xs q ds ps u m g:
    BootMemory.blob xs -> Forall GuardStore.bounded ds ->
    RamRig.run xs 0 [] q ds ps u m (Some 0) -> grant xs m=Station.Allow g ->
    let v:=Window.advance (stage q) ps u in
    g=RamTurns.image xs /\ ClosedSource.fits xs (b xs)=true /\
    exists z,issued xs q ds z v /\ IndexRam.models m (Closed.state z) /\ Closed.status z=0.
  Proof.
    intros X L R G v. destruct (Station.granted _ _ _ _ G) as [f [ts [-> [F P]]]].
    destruct (proj2 (RamRig.candidate h tt _ _ _ _ _ _ (BenchBoot.empty _ X)) q ds L)
      as [_ [_ [_ H]]]. destruct (H _ _ _ _ R) as [A [W [_ [_ J]]]].
    pose proof (eq_trans (eq_sym A) (recognized _ _ _ _ P)) as K.
    destruct (proj1 (Watchdog.certified _ _ _ _ _) K) as [z [E D]].
    rewrite E in W,J,K. cbn [Watchdog.account] in W. rewrite K in W.
    destruct W as [U [_ [vs B]]].
    pose proof (proj1 (proj1 (proj2 (proj2 B)))) as U0. inversion U0;subst vs.
    destruct J as [C [Y _]]. injection C as C.
    assert (T:BenchDemo.decode xs=(f,ts)) by (unfold BenchDemo.decode;now rewrite U).
    assert (T0:b xs=f) by (unfold b;now rewrite T).
    assert (T1:es xs=ts) by (unfold es;now rewrite T).
    subst f ts. split;[reflexivity|]. split;[exact F|]. exists z. now repeat first [assumption|split].
  Qed.
  Definition valid xs:=
    Mvp.typing (Binary.ast (b xs)) [] (es xs) /\
    SparseGuest.initialized (Binary.ast (b xs)) /\
    Deploy.fits false seed xs (b xs) [] [] /\
    Deploy.deployable false seed xs (b xs) [] [] (BenchDemo.init xs).
  Lemma confirmed xs q ds z v:
    issued xs q ds z v -> ClosedSource.fits xs (b xs)=true -> valid xs.
  Proof.
    intros [_ [_ [[_ [R [[[_ [J T]] [L I]] _]]] _]]] F.
    pose proof (ClosedSource.within seed _ _ J F) as Y.
    pose proof (proj2 (Instantiate.exact h tt _ _ _ _ _ _ T (proj2 L)) I) as K.
    assert (N:SparseGuest.initialized (Binary.ast (b xs))).
    { unfold Instantiate.run in K. unfold SparseGuest.initialized.
      destruct (Instantiate.bounds _ _ _);[reflexivity|discriminate]. }
    unfold Instantiate.built in R.
    destruct (Deploy.prepare h tt false _ _ _ _ _ _ _ _ _ _ _ _ R Y)
      as [_ [_ [_ [_ [_ [_ [_ [_ A]]]]]]]].
    exact (conj T (conj N (conj Y A))).
  Qed.
  Definition in_range (rs:list RamTurns.reply):=
    forallb (fun r=>RamTurns.status r<=?7) rs.
  Lemma range ts:in_range (map RamTurns.visible ts)=BenchMeaning.outcomes ts.
  Proof.
    unfold in_range,BenchMeaning.outcomes. induction ts as [|[a z] ts IH];[reflexivity|].
    cbn [map forallb RamTurns.visible RamTurns.status fst snd]. now rewrite IH.
  Qed.
  Definition accepts xs q ds ps u m g rs last:=
    BootMemory.blob xs /\ Forall GuardStore.bounded ds /\
    RamRig.run xs 0 [] q ds ps u m (Some 0) /\
    grant xs m=Station.Allow g /\
    RamTurns.exchange xs true None
      (approved (Window.advance (stage q) ps u) (Station.file g)) rs last.
  Definition verified xs q ds v m g rs last:=
    GuardEnd.physical /\ g=RamTurns.image xs /\
    exists z ts,
      issued xs q ds z v /\ IndexRam.models m (Closed.state z) /\ Closed.status z=0 /\
      map RamTurns.visible ts=rs /\
      BenchDemo.meaning xs ts /\
      Handoff.count Handoff.starts Handoff.Idle (Session.schedule (b xs) ts)=
        match Binary.start (b xs) with Some _=>1%nat|None=>O end /\
      published last (Session.released (b xs) ts) /\
      (in_range rs=true ->
        exists t,BenchMeaning.steps (b xs) (Publication.commit seed [] xs 0 [] z) ts t).
  Theorem execute xs q ds ps u m g rs last:
    accepts xs q ds ps u m g rs last ->
    verified xs q ds (Window.advance (stage q) ps u) m g rs last.
  Proof.
    intros [X [L [R [G H]]]].
    destruct (extract _ _ _ _ _ _ _ X L R G) as [-> [F [z [V [Y Z]]]]].
    destruct (confirmed _ _ _ _ _ V F) as [T [B [J D]]].
    set (v:=Window.advance (stage q) ps u).
    change (RamTurns.exchange xs true None (approved v (b xs)) rs last) in H.
    destruct (RamTurns.history _ _ _ _ _ _ T B H None I) as [ts [S0 K]].
    pose proof (proj2 (proj2 (proj2 (proj2 V)))) as A.
    destruct (GuardSession.checked h (Driver.attach h) id Session.put (BenchDemo.io xs)
      seed xs (b xs) [] (es xs) [] (BenchDemo.init xs) tt false T J D
      (Session.local _ _ _ _ _ _ _) _ _ _ A S0) as [M [C W]].
    split;[exact GuardEnd.exact|]. split;[reflexivity|]. exists z,ts.
    split;[exact V|]. split;[exact Y|]. split;[exact Z|]. split;[exact K|].
    split;[exact M|]. split;[exact C|]. split;[intros p P;exact (GuardSession.published _ (Session.released (b xs) ts) p W P)|].
    rewrite <-K,range. pose proof V as [_ [_ [[_ [_ [_ E]]] _]]].
    rewrite E. exact (BenchMeaning.calls xs _ _ _ _ M).
  Qed.
  Lemma allow xs m z:ClosedSource.fits xs (b xs)=true ->
    IndexRam.models m (Closed.state z) ->
    Publication.verdict xs 0 [] z=Some (Compact.Prepared (b xs) [] (es xs) []) ->
    Closed.status z=0 /\ grant xs m=Station.Allow (RamTurns.image xs).
  Proof.
    intros F Y V.
    pose proof (proj1 (proj2 (proj1 (Publication.exact xs 0 [] z [] _ eq_refl) V))) as K.
    change (Closed.status z=0) in K. split;[exact K|].
    assert (H:Station.predict xs (Station.Bank BootRam.layout m) 0=
      Some (Compact.Prepared (b xs) [] (es xs) [])).
    { rewrite <-K. exact (eq_trans (RamRead.verdict xs 0 [] m z Y) V). }
    unfold grant,Station.finish. now rewrite H,F.
  Qed.
  Theorem implement xs n ts:BenchDemo.usable xs ->
    BootReplay.delivered xs 0 [] n 1 ->
    BenchDemo.sequence xs true None ts ->
    forall q ds d,served (N.to_nat n) ds -> BenchCalls.fair d ->
    exists ps u m last,
      let v:=Window.advance (stage q) ps u in
      let g:=RamTurns.image xs in let rs:=map RamTurns.visible ts in
      accepts xs q ds ps u m g rs last /\
      BenchDemo.wires xs d O None (approved v (b xs)) ts last /\
      verified xs q ds v m g rs last.
  Proof.
    intros [B [F W]] D S0 q ds d [L P] Q.
    pose proof (proj1 (BootReplay.small _) B) as X.
    destruct (BenchBoot.empty _ X) as [_ [_ [_ [N Y]]]].
    destruct (BootReplay.prepared _ _ _ _ D) as [z [R [f [is [types [us E]]]]]].
    pose proof (proj1 (proj1 (Publication.exact xs 0 [] z [] _ eq_refl) E)) as A.
    rewrite W in A. injection A as <- <- <- <-.
    destruct (RamRig.total _ _ _ X N Y q ds L) as [ps [u [m [c C]]]].
    destruct (RamRig.reflect _ _ _ X N Y _ _ _ _ _ _ C L) as [a [H [V _]]].
    destruct (proj2 (Deadline.cut _ _ _ X N Y _ _ _ _ _ _ _ _ L H R)
      ltac:(unfold Window.slots;lia)) as [_ [-> ->]].
    destruct (allow xs m z F V E) as [J G]. rewrite J in C.
    destruct (extract _ _ _ _ _ _ _ X L C G) as [_ [_ [w [U _]]]].
    destruct (confirmed _ _ _ _ _ U F) as [T [I0 _]].
    pose proof (proj2 (proj2 (proj2 (proj2 U)))) as M.
    destruct (RamTurns.implement _ _ _ _ _ T I0 Q S0 None _ O I M) as [last [O0 K]].
    pose proof (conj X (conj L (conj C (conj G O0)))) as Z.
    exists ps,u,m,last. split;[exact Z|]. split;[exact K|exact (execute _ _ _ _ _ _ _ _ _ Z)].
  Qed.
End StationEnd.
