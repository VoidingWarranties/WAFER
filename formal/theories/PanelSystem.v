(* SPDX-License-Identifier: Apache-2.0 *)
(* One run starting before cold reset. Observations and the exact
   metal trajectory share a single choice of intervals. *)
From WAFER Require Export PanelSchedule.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display TreeBench.
Module PanelSystem.
  Local Open Scope N_scope.
  Local Opaque TreeGuardRun.latch TreeGuardRun.output TreeGuardLink.connected
    TreeGuardEvents.trace GateDialogue.history PowerModel.circuit Sequential.tick
    EchoGuest.reset EchoGuest.prepare TagChoice.next TreeOpen.wire TreeTurns.time.
  Local Notation active:=TreeBenchCalls.active.
  Local Notation advance:=TreeTurns.advance.
  Local Notation ready:=HostModule.ready.
  Section Layout.
    Context (b:RouteScene.floor) (R:Contact.piece->Contact.piece->Prop).
    Context (xs:list N) (n:N) (ys:list N).
    Local Notation bounded:=TreeHandoff.bounded.
    Local Notation boot:=(PanelBoot.boot b R xs n ys).
    Local Notation grant:=(PanelBoot.grant b R xs n ys).
    Local Notation physical:=(Panel.physical b R).
    Local Notation wire:=(TreeDock.wire xs n ys).
    Local Notation observed:=(TreeFinish.observed xs n ys).
    Local Notation end_at:=TreeHandoff.ended.
    Local Notation admit:=TreeStage.Admit.
    Local Notation path:=(PanelSeries.path b R).
    Local Notation guest:=(PanelTurn.guest b R).
    Local Notation target:=(EndToEnd.response xs n ys).
    Local Notation specification:=(TreeSystem.specification xs n ys).
    Local Notation pending:=(TreePending.answer xs n ys).
    Definition session s es g rs last log:=bounded es /\ exists v h out l,
      grant s es g v h /\ path false g None v rs out last l /\ log=Panel.plus h l.
    Definition scheduled s es d g rs last log:=bounded es /\ exists v h out l ts,
      grant s es g v h /\ path false g None v rs out last l /\ log=Panel.plus h l /\
      map EchoCheck.output ts=rs /\ PanelSchedule.witness b R g d O None v ts out last l.
    Definition prefix s es g rs prev q log:=bounded es /\ exists v h l,
      grant s es g v h /\ path true g None v rs prev q l /\ log=Panel.plus h l.
    Definition finished:=forall s es g rs last log,session s es g rs last log ->
      physical s log last /\ target g rs /\ Forall TreeEffects.allowed rs /\
      specification g rs last /\
      (TreeSystem.ordinary rs=true -> TreeSystem.permitted xs n ys g rs last).
    Definition open_calls:=forall s es g rs prev q log cmd a ds,
      prefix s es g rs prev q log -> TagChoice.permits g prev cmd a ->
      Forall TreeGuardStore.bounded ds ->
      physical s log q /\ TreeStage.grant_evidence xs n ys g /\
      (exists ps u m c k,guest g prev a q ds ps u m c k) /\
      (forall ps u m c k,guest g prev a q ds ps u m c k ->
        physical s (Panel.plus log k) (advance (active q a) ps u) /\
        pending g rs prev q cmd a ds ps u m c).
    Definition acceptance:=exists k,forall s es,bounded es -> served k es ->
      forall d,TreeBenchCalls.fair d -> forall g rs,
        ((exists last log,session s es g rs last log) <-> target g rs) /\
        (target g rs -> exists last log,scheduled s es d g rs last log).
    Hypothesis B:RouteScene.read b.
    Hypothesis H:Connectivity.interpretation R.
    Hypothesis I:TreeProfile.input xs n ys.
    Theorem sound:finished.
    Proof.
      intros s es g rs last log [L [v [h [out [l [G [P ->]]]]]]].
      split.
      - exact (Panel.join _ _ B H _ _ _ _ _ (PanelBoot.delivery _ _ _ _ _ B H _ _ _ _ _ G)
          (PanelSeries.contiguous _ _ B H _ _ _ _ _ _ _ _ P)).
      - pose proof (proj1 (PanelBoot.exposed _ _ _ _ _ B H I _ _ _ _ L) (ex_intro _ h G)) as Y.
        pose proof (PanelSeries.finished _ _ B H _ _ _ _ _ _ _ P) as Z.
        exact (WAFERProof.sound _ _ _ I _ _ _ _ _ (conj L (ex_intro _ v (conj Y Z)))).
    Qed.
    Theorem partial:open_calls.
    Proof.
      intros s es g rs prev q log cmd a ds [L [v [h [l [G [P ->]]]]]] A D.
      pose proof (Panel.join _ _ B H _ _ _ _ _ (PanelBoot.delivery _ _ _ _ _ B H _ _ _ _ _ G)
        (PanelSeries.contiguous _ _ B H _ _ _ _ _ _ _ _ P)) as Z.
      pose proof (proj1 (PanelBoot.exposed _ _ _ _ _ B H I _ _ _ _ L) (ex_intro _ h G)) as Y.
      pose proof (PanelSeries.pending _ _ B H _ _ _ _ _ _ _ P) as W.
      destruct (WAFERProof.partial _ _ _ I _ _ _ _ _ _ _ _ _ _ L Y W A D)
        as [J [[ps [u [m [c E]]]] F]].
      split;[exact Z|]. split;[exact J|]. split.
      - pose proof (proj2 (PanelBoot.accepted _ _ _ _ _ B H I _ _ _ _ _ L G)) as Q.
        pose proof (PanelTurn.first _ _ (proj1 J) Q) as T.
        pose proof (PanelTurn.after _ _ _ _ _ _ (proj1 J) W T) as U.
        exists ps,u,m,c. exact (PanelTurn.encode _ _ B H _ _ _ _ _ _ _ _ _
          (PanelTurn.allowed _ _ _ _ _ U A) E).
      - intros ps0 u0 m0 c0 k C.
        exact (conj (Panel.join _ _ B H _ _ _ _ _ Z
          (PanelTurn.contiguous _ _ B H _ _ _ _ _ _ _ _ _ _ C))
          (F _ _ _ _ (PanelTurn.wire _ _ B H _ _ _ _ _ _ _ _ _ _ C))).
    Qed.
    Lemma project s es d g rs last log:scheduled s es d g rs last log -> session s es g rs last log.
    Proof.
      intros [L [v [h [out [l [ts [G [P [U _]]]]]]]]].
      split;[exact L|]. exists v,h,out,l. exact (conj G (conj P U)).
    Qed.
    Theorem complete:acceptance.
    Proof.
      destruct (WAFERProof.complete _ _ _ I) as [k K]. exists k.
      intros s es L D d F g rs.
      destruct (proj2 (K s es L) D) as [_ [_ Y]].
      assert (T:target g rs -> exists last log,scheduled s es d g rs last log).
      { intro G. destruct (proj2 (Y d F g rs) G) as [last [v [ts [M _]]]].
        destruct (proj2 (PanelBoot.exposed _ _ _ _ _ B H I _ _ _ _ L) M) as [h A].
        destruct (PanelBoot.accepted _ _ _ _ _ B H I _ _ _ _ _ L A) as [[J _] Q].
        destruct G as [_ [us [P C]]]. pose proof (GuestReplay.realize _ _ J P) as Z.
        destruct (TreeEchoWire.physical _ _ _ _ Z d F O v Q) as [y [U _]].
        destruct (PanelSchedule.replay _ _ B H _ _ _ _ _ J F Z O None _ _ eq_refl Logic.I U)
          as [out [l [W E]]].
        exists y,(Panel.plus h l). split;[exact L|]. exists v,h,out,l,us.
        rewrite <-C. exact (conj A (conj E (conj eq_refl (conj eq_refl W)))). }
      split;[|exact T]. split.
      - intros [last [l P]]. exact (proj1 (proj2 (sound _ _ _ _ _ _ P))).
      - intro G. destruct (T G) as [last [l P]]. exists last,l. exact (project _ _ _ _ _ _ _ P).
    Qed.
  End Layout.
End PanelSystem.
