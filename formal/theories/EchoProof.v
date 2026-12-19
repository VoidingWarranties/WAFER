(* SPDX-License-Identifier: Apache-2.0 *)
(* From raw boot inputs all the way through the guest on the routed
   processor. The WasmCert initial store is the exact store committed
   by the frozen boot run. *)
From Sable Require Export EchoWire RapidBoot EchoStation.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module EchoProof.
  Local Open Scope N_scope.
  Import HostModule.
  Local Notation h:=EchoHost.service.
  Local Notation bytes:=RapidBoot.bytes.
  Local Notation count:=RapidBoot.count.
  Local Notation catalog:=RapidBoot.catalog.
  Local Notation clocks:=RapidBoot.clocks.
  Local Opaque GuardRun.latch GuardRun.output PowerModel.circuit BootSource.rom BootSeed.file
    BootLaunch.machine Compact.predict Publication.verdict Instantiate.after GateDialogue.history.
  Definition choose e:=
    match CatalogBytes.decode (count e) (catalog e) with
    | Some en=>match Compact.predict en Receipt.cap (bytes e) with
      | Compact.Prepared b is es us=>
          option_map (fun g=>(g,us)) (install (bytes e) en b is es)
      | _=>None end
    | None=>None end.
  Definition input e g us:=
    ready g /\ code g=bytes e /\ CatalogBytes.decode (count e) (catalog e)=Some (env g) /\
    HostLink.checked (env g) (bytes e) (file g) (imports g) (exports g) us /\
    install (bytes e) (env g) (file g) (imports g) (exports g)=Some g.
  Lemma selected e g us:choose e=Some (g,us) -> input e g us.
  Proof.
    unfold choose. destruct (CatalogBytes.decode _ _) as [en|] eqn:E;[|discriminate].
    destruct (Compact.predict _ _ _) as [why|b is es ws] eqn:C;[discriminate|].
    destruct (install _ _ _ _ _) as [p|] eqn:M;[|discriminate]. intro H. injection H as -> ->.
    destruct (admitted _ _ _ _ _ _ _ C M) as [R [X [Y [Z [I O]]]]].
    unfold input. rewrite X,Y,Z,I,O. exact (conj R (conj eq_refl (conj E (conj C M)))).
  Qed.
  Definition issued e g us a ds z v:=
    BenchBoot.issued h (initial g) (directory g) (env g) (bytes e) (count e) (catalog e) (clocks e)
      (file g) (imports g) (exports g) us a ds z v (bindings g).
  Definition commit e g z:=Publication.commit (initial g) (directory g)
    (bytes e) (count e) (catalog e) z.
  Theorem grant e g us:input e g us -> RapidBoot.verified e -> RapidBoot.result e=1 ->
    forall a ds,Bench.served (N.to_nat (clocks e)) ds -> exists z v,issued e g us a ds z v.
  Proof.
    intros [R [X [D [L _]]]] [A [B [C [_ T]]]] H a ds P. rewrite H in T.
    assert (I:BenchBoot.inputs (initial g) (directory g) (env g) (bytes e) (count e) (catalog e))
      by exact (conj D (conj (HostCatalog.agreement _) (conj A (conj B C)))).
    destruct (BenchBoot.grant h [] _ _ _ _ _ _ I _ _ _ _ _ T L a ds P) as [z [v [vs J]]].
    pose proof (proj1 (proj2 (proj1 (proj2 (proj2 J))))) as Q.
    pose proof (accepted _ R) as U. unfold valid,HostLink.installed in U. rewrite X in U.
    change (HostLink.installed (env g) (bytes e) (file g) (imports g) (exports g) vs) in Q.
    unfold HostLink.installed in Q. rewrite U in Q. inversion Q;subst vs.
    exists z,v. exact J.
  Qed.
  Theorem handoff e g us a ds z v:input e g us -> issued e g us a ds z v ->
    commit e g z=final g /\
    forall m,IndexRam.models m (Closed.state z) ->
      EchoBoot.finish (bytes e) (count e) (catalog e) m (Closed.status z)=EchoBoot.Admit g.
  Proof.
    intros [_ [X [D [_ E]]]] [[_ [_ [_ [_ [_ U]]]]] [_ [[_ [_ [_ F]]] _]]].
    split.
    - unfold final,ast. exact F.
    - intros m J. pose proof (RamRead.verdict (bytes e) (count e) (catalog e) _ _ J) as W.
      change (RamRead.decision (bytes e) (count e) (catalog e) m (Closed.status z)=
          Publication.verdict (bytes e) (count e) (catalog e) z) in W.
      rewrite U in W. unfold RamRead.decision in W. rewrite D in W.
      unfold EchoBoot.finish,EchoBoot.decide. now rewrite D,W,E.
  Qed.
  Definition covered e g us ts:=
    forall a ds delay,Bench.served (N.to_nat (clocks e)) ds -> BenchCalls.fair delay ->
    exists z v last,
      issued e g us a ds z v /\
      (forall m,IndexRam.models m (Closed.state z) ->
        EchoBoot.finish (bytes e) (count e) (catalog e) m (Closed.status z)=EchoBoot.Admit g) /\
      EchoWire.live g delay O None (Bench.approved v (file g)) ts last /\
      EchoHistory.meaning g None [] (commit e g z) ts /\
      EchoSchedule.counted g ts /\
      Bench.published last (Session.released (file g) ts).
  Theorem complete e g us ts:input e g us -> RapidBoot.verified e -> RapidBoot.result e=1 ->
    EchoWire.sequence g true None ts -> covered e g us ts.
  Proof.
    intros I V H S a ds delay P Q.
    destruct (grant _ _ _ I V H a ds P) as [z [v B]].
    destruct (handoff _ _ _ _ _ _ _ I B) as [F W].
    destruct (EchoWire.run _ _ delay (Bench.approved v (file g)) (proj1 I) S Q (proj2 (proj2 (proj2 (proj2 B)))))
      as [last [L [M [C T]]]].
    exists z,v,last. rewrite F. exact (conj B (conj W (conj L (conj M (conj C T))))).
  Qed.
  Definition reductions e g us ts:=
    forall a ds delay,Bench.served (N.to_nat (clocks e)) ds -> BenchCalls.fair delay ->
    exists z v last x s,
      issued e g us a ds z v /\
      EchoWire.live g delay O None (Bench.approved v (file g)) ts last /\
      EchoHistory.steps g [] (commit e g z) ts x s /\
      EchoSchedule.counted g ts /\
      Bench.published last (Session.released (file g) ts).
  Theorem observed e g us ts:covered e g us ts -> EchoHistory.outcomes ts=true ->
    reductions e g us ts.
  Proof.
    intros C O a ds delay P Q.
    destruct (C a ds delay P Q) as [z [v [last [B [_ [L [M T]]]]]]].
    destruct (EchoHistory.calls _ _ _ _ _ M O) as [x [s W]].
    exists z,v,last,x,s. exact (conj B (conj L (conj W T))).
  Qed.
End EchoProof.
