(* SPDX-License-Identifier: Apache-2.0 *)
(* Every operation certified in the live world has a physical
   execution on the same routed macro. Keep the guard frame and
   the substrate state, so the intervals can be joined later. *)
From Sable Require Export RelayGate RelayFees RelayScreen PanelEnvironment.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations TreeBench.
Module RelayClock.
  Local Open Scope N_scope.
  Import EchoHost RelayWorld.
  Local Opaque TreeGuardRun.latch TreeGuardRun.output Sequential.tick
    TreeGuardRun.restore PowerModel.circuit TreeGuardLink.connected TreeGuardEvents.trace
    TreeDock.wire TreeEnvironment.decision RelayScreen.start TreeInit.start.
  Local Notation clean:=TreeGuardPhase.clean.
  Local Notation cap:=TreeProfile.cap.
  Local Notation gc:=TreeProfile.collect.
  Local Notation ended:=TreeHandoff.ended.
  Definition fee t:=TreeDelivery.cycles (moves t).
  Definition command (v:@Install.status hf):=match v with
    | Install.Failed _=>Deny
    | Install.Success b _ _ _ _=>Admit (TreeGuardEnd.starts b) end.
  Definition phase (v:@Install.status hf):=match v with
    | Install.Failed _=>Handoff.Aborted
    | Install.Success b _ _ _ _=>TreeGuardEnd.begin_at b end.
  Definition prior_mode a:=match Session.key a with
    | None=>Handoff.Start1 | Some _=>Handoff.Ready end.
  Lemma interlock q a:clean (board q) (prior_mode a) -> TreeBenchCalls.interlock q a.
  Proof.
    intro Q.
    enough (E:(match Session.key a with None=>True|Some _=>held q Launch end) /\
      clean (board (TreeBenchCalls.select q a)) (TreeGuardPhase.first (TreeGuardSession.engine a))).
    { destruct E as [A G]. split;[exact A|].
      exact (TreeGuardPhase.gap _ _ (pins (TreeBenchCalls.select q a) Wait)
        (pins (TreeBenchCalls.gap q a) Wait) (TreeGuardSession.run a) G (awake _) (awake _)). }
    unfold prior_mode in Q. unfold TreeBenchCalls.select,TreeGuardSession.engine.
    destruct (Session.key a);[|exact (conj I Q)].
    exact (TreeGuardPhase.launch _ (pins q Launch) Q eq_refl eq_refl).
  Qed.
  Lemma shorten {M} (io:Peripheral.port M) n m l b z:Closed.run io n m l b=Some z ->
    Closed.run io (Closed.clocks z) m l b=Some z.
  Proof.
    revert m l b z. induction n as [|n IH];intros m l b z;[discriminate|].
    cbn [Closed.run]. destruct (_ && _) eqn:K;[discriminate|].
    destruct (Peripheral.respond _ _ _ _) as [[c|a c t u es]|] eqn:W;try discriminate.
    - injection 1 as <-. cbn [Closed.clocks Closed.finish Closed.run]. now rewrite K,W.
    - destruct (Closed.run _ _ _ _ _) as [v|] eqn:E;[|discriminate].
      injection 1 as <-. cbn [Closed.clocks Closed.prefix Closed.run].
      now rewrite K,W,(IH _ _ _ _ E).
  Qed.
  Local Opaque Closed.run.
  Section Floor.
    Context (floor:RouteScene.floor) (R:Contact.piece->Contact.piece->Prop).
    Local Notation physical:=(Panel.physical floor R).
    Local Notation boot:=(PanelBoot.boot floor R).
    Local Notation control:=(Panel.control floor R).
    Local Notation edge:=(PanelBus.edge floor R).
    Definition install w xs t v y ds l q:=
      exists e ps u m head last,
        CatalogBytes.decode (count t) (catalog t)=Some e /\
        Claims.synced (live w) (RelayCatalog.public w t) e /\
        boot xs (count t) (catalog t) y ds ps u m (Some 0) head /\
        TreeEnvironment.decision (live w) (RelayCatalog.public w t) e xs m 0=Some v /\
        TreeEnvironment.commit (live w) (RelayCatalog.public w t) e xs m 0=Install.commit (live w) v /\
        control (ended y ps u) (command v) last /\
        q=pause (ended y ps u) (command v) /\ l=Panel.plus head last.
    Definition approval w xs t v:=
      RelayGate.resolved w xs t v /\
      (exists b,TreeBudget.accepted gc cap (moves t) (TreeInit.start xs (count t) (catalog t)) b) /\
      (exists z,TreeQuota.engine gc cap (TreeInit.start xs (count t) (catalog t)) (fee t) z /\
        Closed.status z=0 /\ N.of_nat (Closed.clocks z)=242+704*moves t) /\
      forall y ds,served (fee t) ds ->
        exists l q,install w xs t v y ds l q /\ physical y l q /\ clean (board q) (phase v).
    Definition booted b:=approval (prior b) (source b) (advice b) (verdict b).
    Definition operate t y ds z l q:=
      edge (RelayBank.port (owner t)) (RelayScreen.start t) y (task t) ds z q l /\
      TreeGuardLink.committed (TreeGuardSession.engine (task t)) (board q) (Closed.status z).
    Definition completed t:=exists z,RelayScreen.finished t z /\
      forall y ds,clean (board y) (prior_mode (task t)) -> served (Closed.clocks z) ds ->
        exists l q,operate t y ds z l q /\ physical y l q.
    Definition verified:=Policy booted completed.
    Definition probe:=Checker RelayGate.check RelayScreen.test.
    Hypothesis B:RouteScene.read floor.
    Hypothesis H:Connectivity.interpretation R.
    Lemma turn_ok t:RelayFixed.fixed (live (origin t)) (final t) ->
      RelayScreen.test t=true -> completed t.
    Proof.
      intros A V. destruct (RelayScreen.checked _ A V) as [z [E O]].
      exists z. split;[exact (conj E O)|].
      intros y ds D S. pose proof (interlock y (task t) D) as G.
      assert (W:Closed.run (TreePermit.limited (Handoff.private (TreeGuardSession.engine (task t)))
        (RelayBank.port (owner t))) (Closed.clocks z) (RelayScreen.start t)
        Peripheral.Idle PhysicalState.empty=Some z).
      { rewrite TreeGuardSession.private. exact (shorten _ _ _ _ _ _ E). }
      destruct (TreeBench.run _ _ (TreeBenchCalls.gap y (task t)) _ _ _ _
        (TreeGuardSession.run _) (proj2 (proj2 (proj2 G))) W S) as [u [P K]].
      destruct (PanelBus.make _ _ _ B H _ _ _ _ _ _ G P) as [l M].
      exists l,u. exact (conj (conj M K) (PanelBus.contiguous _ _ _ B H _ _ _ _ _ _ _ M)).
    Qed.
    Lemma funded w xs t v:RelayGate.resolved w xs t v -> RelayFees.bill xs t=true ->
      approval w xs t v.
    Proof.
      intros X F. split;[exact X|]. destruct X as [_ [I [e [C [K P]]]]].
      destruct (TreeLedger.bounded _ _ _ _ I F) as [a T].
      split;[now exists a|].
      destruct (TreeQuota.certified _ _ _ _ _ T) as [z [E [[Z _] J]]].
      split;[exists z;exact (conj E (conj Z J))|].
      intros y ds [Y M].
      destruct (TreeTerminal.fair gc cap xs (count t) (catalog t)
        (board (armed y)) (chip (TreeBench.stage y)) ds _ _ E (TreeHandoff.start y) Y M)
        as [[ps [u G]] _].
      rewrite Z in G.
      destruct (TreeDock.reverse xs (count t) (catalog t) y ds ps u _ _ G) as [ram [U0 _]].
      destruct (proj2 (PanelBoot.exact _ _ _ _ _ B H y ds ps u ram (Some 0)) U0)
        as [l L].
      pose proof (PanelBoot.contiguous _ _ _ _ _ B H _ _ _ _ _ _ _ L) as W.
      destruct (TreeEnvironment.observed service (history w) (live w) (RelayCatalog.public w t)
        e xs (count t) (catalog t) I C K y ds ps u _ _ Y U0) as [A V].
      assert (S:TreeProfile.space xs (count t) (catalog t)) by now exists (moves t),a.
      pose proof (proj2 (V v) (conj S P)) as D.
      set (m:=ended y ps u) in *.
      assert (R0:held m (command v) /\ clean (board (pause m (command v))) (phase v)).
      { unfold TreeEnvironment.application in A. rewrite D in A.
        destruct v as [r|b is es vs z0].
        - destruct A as [_ [_ [_ [U [Q _]]]]]. exact (conj U Q).
        - exact (proj1 (proj2 (proj2 (proj2 A)))). }
      pose proof (proj2 (Panel.boundary _ _ B H m (command v) (Panel.single (sample m)))
        (conj (proj1 R0) eq_refl)) as G0.
      exists (Panel.plus l (Panel.single (sample m))),(pause m (command v)). split.
      - exists e,ps,u,ram,l,(Panel.single (sample m)).
        refine (conj C (conj K (conj L (conj D (conj _ (conj G0 (conj eq_refl eq_refl))))))).
        unfold TreeEnvironment.commit. now rewrite D.
      - destruct G0 as [lane [_ [_ [_ T0]]]].
        exact (conj (Panel.join _ _ B H _ _ _ _ _ W T0) (proj2 R0)).
    Qed.
    Lemma sound:correct (RelayFees.charge probe) verified.
    Proof.
      split.
      - intros w xs t v V G. apply andb_true_iff in G as [F A].
        exact (funded _ _ _ _ (RelayGate.sound _ _ _ _ V A) F).
      - exact turn_ok.
    Qed.
    Theorem ready w acts:RelayFees.paid acts=true -> check probe w acts=true ->
      exists u,script verified w acts u.
    Proof.
      intros A C. exact (certify _ _ sound _ _ (RelayFees.checked _ _ _ A C)).
    Qed.
  End Floor.
End RelayClock.
