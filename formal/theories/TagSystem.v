(* SPDX-License-Identifier: Apache-2.0 *)
(* The runner sees only requests, a deadline and the processor pins.
   The equations below range over successful boot grants and all
   completed invocations including traps, stack and transport faults. *)
From Sable Require Export TagBoot.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Import Bench.
Module TagSystem.
  Local Open Scope N_scope.
  Local Opaque Tagged.trace TagCount.clocks GuardRun.latch GuardRun.output
    BootRam.start BootSeed.file BootLaunch.machine EchoBoot.finish Publication.verdict.
  Import HostModule TagBoot.
  Definition generation xs n ys a ds k g rs last:=
    exists ps u t,attempt xs n ys a ds ps u t (Some 0) /\
      elapsed xs n ys a ds ps=k /\
      Runner.prepare t=TagChoice.admit g /\
      TagSession.stream g None (approved (stopped a ps u) (file g)) rs last.
  Definition specification xs n ys a ds k g rs last:=
    let e:=RapidBoot.Input xs n ys k 1 in
    exists z us v ts,EchoProof.input e g us /\ EchoProof.issued e g us a ds z v /\
      map EchoCheck.output ts=rs /\
      EchoHistory.meaning g None [] (EchoProof.commit e g z) ts /\
      EchoSchedule.counted g ts /\ published last (Session.released (file g) ts).
  Theorem refine xs n ys a ds k g rs last:size xs n ys ->
    generation xs n ys a ds k g rs last -> specification xs n ys a ds k g rs last.
  Proof.
    intros S0 [ps [u [t [A [<- [L T]]]]]].
    destruct (issue _ _ _ _ _ _ _ _ _ S0 A L) as [z [us [I W]]].
    destruct (TagSession.verified _ _ _ _ (proj1 I) (proj2 (proj2 (proj2 (proj2 W)))) T)
      as [ts [C [M V]]].
    exists z,us,(stopped a ps u),ts. rewrite <-(proj1 (EchoProof.handoff _ _ _ _ _ _ _ I W)) in M.
    exact (conj I (conj W (conj C (conj M V)))).
  Qed.
  Definition actual e g rs a ds last:=
    generation (RapidBoot.bytes e) (RapidBoot.count e) (RapidBoot.catalog e)
      a ds (RapidBoot.clocks e) g rs last.
  Theorem encode e g us ts:EchoProof.input e g us -> RapidBoot.verified e ->
    RapidBoot.result e=1 -> EchoWire.sequence g true None ts ->
    forall a ds d,Forall StationWire.normal ds -> served (N.to_nat (RapidBoot.clocks e)) ds ->
    StationWire.regular d -> BenchCalls.fair d ->
    exists last,actual e g (map EchoCheck.output ts) a ds last.
  Proof.
    intros I V K T a ds d L P R D.
    destruct (EchoProof.grant _ _ _ I V K a ds P) as [z [v W]].
    destruct (EchoProof.handoff _ _ _ _ _ _ _ I W) as [_ H].
    destruct W as [[_ [F [J [_ [_ Q]]]]] [_ [_ [_ B]]]].
    destruct I as [G [_ [E _]]]. destruct V as [X [N [Y _]]].
    assert (C:Closed.status z=0) by exact (proj1 (proj2 (proj1 (Publication.exact _ _ _ _ _ _ E) Q))).
    destruct (TagBoot.encode _ _ _ _ _ _ _ (conj X (conj N Y)) L J)
      as [ps [m [U [M [A Z]]]]].
    specialize (H m M). rewrite C in H,U.
    destruct (EchoWire.physical _ _ _ _ T _ D O _ B) as [last [Y0 _]].
    exists last,ps,(board v),(Tagged.loading (RapidBoot.bytes e) (RapidBoot.count e) (RapidBoot.catalog e) m).
    split;[exact U|]. split;[exact (eq_trans Z (proj2 F))|].
    split;[exact (proj2 (grant _ _ _ _ _) H)|]. rewrite A.
    exact (TagSession.encode _ _ _ _ _ G R T O None _ _ eq_refl Logic.I Y0).
  Qed.
  Definition ordinary (rs:list EchoCheck.observation):=
    forallb (fun r=>EchoCheck.status r<=?7) rs.
  Lemma codes ts:ordinary (map EchoCheck.output ts)=EchoHistory.outcomes ts.
  Proof.
    unfold ordinary,EchoHistory.outcomes. induction ts as [|t ts IH];[reflexivity|].
    cbn [map forallb]. rewrite IH. reflexivity.
  Qed.
  Definition permitted xs n ys a ds k g rs last:=
    let e:=RapidBoot.Input xs n ys k 1 in
    exists z us v ts y u,EchoProof.input e g us /\ EchoProof.issued e g us a ds z v /\
      map EchoCheck.output ts=rs /\
      EchoHistory.steps g [] (EchoProof.commit e g z) ts y u /\
      EchoSchedule.counted g ts /\ published last (Session.released (file g) ts).
  Theorem reduces xs n ys a ds k g rs last:size xs n ys ->
    generation xs n ys a ds k g rs last -> ordinary rs=true ->
    permitted xs n ys a ds k g rs last.
  Proof.
    intros X W H. destruct (refine _ _ _ _ _ _ _ _ _ X W) as [z [us [v [ts [I [B [<- [M T]]]]]]]].
    rewrite codes in H.
    destruct (EchoHistory.calls _ _ _ _ _ M H) as [y [u J]].
    exists z,us,v,ts,y,u. exact (conj I (conj B (conj eq_refl (conj J T)))).
  Qed.
  Definition example e rs:=
    exists g,forall a ds,Forall StationWire.normal ds -> served (N.to_nat (RapidBoot.clocks e)) ds ->
    exists last,actual e g rs a ds last /\
      permitted (RapidBoot.bytes e) (RapidBoot.count e) (RapidBoot.catalog e)
        a ds (RapidBoot.clocks e) g rs last.
  Theorem exercise e rs:EchoCheck.claim e rs -> RapidBoot.result e=1 ->
    ordinary rs=true -> example e rs.
  Proof.
    intros [g [us [ts [I [V [T [<- _]]]]]]] K H.
    exists g. intros a ds L P.
    destruct (encode _ _ _ _ I V K T a ds _ L P StationWire.prompt BenchCalls.immediate)
      as [last J].
    destruct V as [X [N [Y _]]]. exists last. split;[exact J|].
    exact (reduces _ _ _ _ _ _ _ _ _ (conj X (conj N Y)) J H).
  Qed.
  Corollary certify e rs:RapidBoot.verified e -> EchoCheck.test e rs=true ->
    ordinary rs=true -> example e rs.
  Proof.
    intros V T O. apply exercise;[exact (EchoCheck.checked _ _ V T)| |exact O].
    unfold EchoCheck.test in T. now apply andb_true_iff in T as [K _];apply N.eqb_eq.
  Qed.
End TagSystem.
