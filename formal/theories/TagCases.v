(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export TagSystem TagReject EchoEdges BootCases.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Import Bench.
Module TagCases.
  Local Open Scope N_scope.
  Local Opaque GuardRun.latch GuardRun.output GuardStore.probe GuardStore.send
    GateDialogue.history PowerModel.circuit Sequential.tick Tagged.trace TagCount.clocks
    BootRam.start BootSeed.file BootLaunch.machine.
  Import TagBoot RapidBoot.
  Definition refusal e r:=
    forall a ds,Forall StationWire.normal ds -> served (N.to_nat (clocks e)) ds ->
    exists ps u t,attempt (bytes e) (count e) (catalog e) a ds ps u t (Some 1) /\
      elapsed (bytes e) (count e) (catalog e) a ds ps=clocks e /\
      TagReject.reason t 1=Some (Receipt.code r) /\
      TagReject.locked (stopped a ps u).
  Theorem deny e r:verified e -> result e=1+Receipt.code r -> refusal e r.
  Proof.
    intros [X [N [Y [_ G]]]] K a ds L P. rewrite K in G.
    destruct (BootReplay.rejected _ _ _ _ r G) as [z [F V]].
    destruct (loader _ _ _ _ _ F a ds P) as [v W].
    destruct (TagBoot.encode _ _ _ _ _ _ _ (conj X (conj N Y)) L W)
      as [ps [m [T [M [A Z]]]]].
    pose proof (RamRead.verdict (bytes e) (count e) (catalog e) _ _ M) as Q.
    unfold Publication.verdict in V. rewrite V in Q. unfold RamRead.decision in Q.
    destruct (CatalogBytes.decode (count e) (catalog e)) eqn:D;[|discriminate].
    assert (C:Closed.status z=1) by exact (proj1 (proj2 (proj1 (Publication.exact _ _ _ _ _ _ D) V))).
    rewrite C in T,Q.
    exists ps,(board v),(Tagged.loading (bytes e) (count e) (catalog e) m).
    split;[exact T|]. split;[exact (eq_trans Z (proj2 F))|].
    split.
    - apply TagReject.rejected_code. unfold EchoBoot.finish,EchoBoot.decide. now rewrite D,Q.
    - rewrite A. exact (denial _ _ _ _ _ _ _ W).
  Qed.
  Theorem aliases:TagSystem.example EchoEdges.aliases EchoEdges.writes.
  Proof. apply TagSystem.exercise;[exact EchoEdges.globals|reflexivity|vm_compute;reflexivity]. Qed.
  Theorem callbacks:TagSystem.example EchoEdges.hosted EchoEdges.traffic.
  Proof. apply TagSystem.exercise;[exact EchoEdges.callbacks|reflexivity|vm_compute;reflexivity]. Qed.
  Definition release (rs:list EchoCheck.observation):=
    match rs with
    | []=>true
    | r::_=>match EchoCheck.input r with Some _=>true|None=>EchoCheck.status r=?0 end end.
  Lemma flag g q ts last:EchoSchedule.series g true None q ts last ->
    Session.released (HostModule.file g) ts=release (map EchoCheck.output ts).
  Proof.
    intro S0. inversion S0 as [first prev y F|first prev y a l f t u z tail last0 A K D M C];subst.
    - unfold Session.released. now rewrite (F eq_refl).
    - destruct A as [_ E]. unfold Session.released,release.
      cbn [EchoCheck.output EchoCheck.input EchoCheck.status map fst snd].
      unfold EchoChoice.key. destruct (Session.key a) eqn:X;cbn [Exports.first] in E;
        destruct E as [H _];change (mod_start (Binary.ast (HostModule.file g))) with (Binary.start (HostModule.file g)) in H;
        rewrite H;reflexivity.
  Qed.
  Theorem publication e rs g a ds last:size (bytes e) (count e) (catalog e) ->
    TagSystem.actual e g rs a ds last -> published last (release rs).
  Proof.
    intros S0 [ps [u [t [A [_ [L T]]]]]].
    destruct (issue _ _ _ _ _ _ _ _ _ S0 A L) as [z [us [I W]]].
    destruct (TagSession.decode _ _ _ _ _ (proj1 I) T None Logic.I) as [ts [C <-]].
    pose proof (proj2 (proj2 (proj2 (proj2 W)))) as D.
    destruct (EchoSchedule.checked _ _ _ _ (proj1 I) D C) as [_ [_ H]].
    rewrite <-(flag _ _ _ _ C). intros p V. exact (GuardSession.published _ _ p H V).
  Qed.
  Definition trap:=Input
    (List.concat [
[0;97;115;109;1;0;0;0;1;8;2;96;1;127;0;96;0;0;2;7;1;1;109;1;102;0;0;3;3;2;1;1;7;10;1;6;104;105;100;100;101;110;0;2;8;1;1;10;16;2;7;0;65;12;16;0;0;11;6;0;65;13;16;0];
[11]]) 1
    [36;0;0;0;1;0;0;0;37;0;0;0;1;0;0;0;0;0;0;0;38;0;0;0;1;0;0;0;64;0;0;0;0;0;0;0;109;102;127] 818621 1.
  Definition effects:=[EchoCheck.Seen None 256 1 None [[(127,12)]]].
  Theorem hidden:exists g,forall a ds,Forall StationWire.normal ds -> served (N.to_nat (clocks trap)) ds ->
    exists last,TagSystem.actual trap g effects a ds last /\
      TagSystem.permitted (bytes trap) (count trap) (catalog trap) a ds (clocks trap) g effects last /\
      published last false.
  Proof.
    assert (V:verified trap) by (apply certify;vm_compute;reflexivity).
    assert (D:TagSystem.example trap effects) by
      (apply TagSystem.certify;[exact V|vm_compute;reflexivity|vm_compute;reflexivity]).
    destruct D as [g H]. exists g. intros a ds L P.
    destruct (H a ds L P) as [last [R T]]. exists last. split;[exact R|]. split;[exact T|].
    destruct V as [X [N [Y _]]].
    exact (publication _ _ _ _ _ _ (conj X (conj N Y)) R).
  Qed.
  Definition negative xs k r:=refusal (Input xs 0 [] k (1+Receipt.code r)) r.
  Theorem rejected:
    negative [] 9371 Install.BadBytes /\
    negative BootCases.extension 127305 Install.BadBytes /\
    negative BootCases.invalid 112440 Install.Invalid /\
    negative BootCases.external 231192 Install.Unlinked /\
    negative BootCases.segment 259492 Install.Segment /\
    negative BootCases.over 309094 Install.Exhausted.
  Proof.
    repeat apply conj;apply deny;try reflexivity;apply certify;vm_compute;reflexivity.
  Qed.
End TagCases.
