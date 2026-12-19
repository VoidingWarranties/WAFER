(* SPDX-License-Identifier: Apache-2.0 *)
(* Open observations on the same metal trajectory, from cold reset and installation to a partially transmitted command. *)
From Sable Require Export HostedPast.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module HostedScope.
  Local Open Scope N_scope.
  Import HostedEntry HostedState HostedGuard TreeBench.
  Local Opaque PowerModel.circuit TreeGuardRun.latch TreeGuardRun.output
    Session.prepare GateDialogue.history TreeGuardSession.initialize TreeGuardLink.connected.
  Section Client.
    Context (floor:RouteScene.floor) (R:Contact.piece->Contact.piece->Prop).
    Context {hf:eqtype.Equality.type} (g:@guest hf) (h:host hf).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Local Notation X:=(eqtype.Equality.sort (host_state h)).
    Local Notation mem:=(X*Snapshot.store)%type.
    Local Notation turn:=(Session.request*Closed.result mem)%type.
    Context (run0:Mailbox.handler X) (initial:X).
    Local Notation io:=(device g h run0).
    Local Notation load:=(prepare g h initial).
    Local Notation before:=(HostedTrace.before g h initial).
    Local Notation history:=(HostedTrace.history g h run0 initial).
    Local Notation physical:=(Panel.physical floor R).
    Local Notation clean:=TreeGuardPhase.clean.
    Local Notation engine:=TreeGuardSession.engine.
    Local Notation active:=TreeBenchCalls.active.
    Local Notation wire:=(HostedOpen.wire g h run0 initial).
    Local Notation running:=(HostedPast.running floor R g h run0 initial).
    Definition sample prev a q ds ps u b c l:=exists k w,
      Panel.commands floor R q (Panel.rest a) k (active q a) /\
      Panel.blocks floor R io (load prev a) (active q a) ds ps w u b c /\
      l=Panel.plus k (Panel.Log ps w).
    Definition contract q0 l0 q:=forall ts first prev v l a ds,
      running true None q ts first prev v l -> accept g first a -> Forall TreeGuardStore.bounded ds ->
      physical q0 (Panel.plus l0 l) v /\ Forall (HostedTrace.allowed h) ts /\
      exists x st m,history None initial (final g) ts x st /\ before prev x st /\
        load prev a=(x,m) /\ selected g a /\ invocation g a st m /\
        (exists ps u b c k,sample prev a v ds ps u b c k) /\
        (forall ps u b c k,sample prev a v ds ps u b c k ->
          physical q0 (Panel.plus (Panel.plus l0 l) k) (Panel.advance (active v a) ps u) /\
          HostedOpen.answer g h run0 initial a x st m v ds ps u b c).
    Hypothesis B:RouteScene.read floor.
    Hypothesis H:Connectivity.interpretation R.
    Hypothesis A:HostedEntry.ready g.
    Context (trap:External.reports X).
    Hypothesis K:service g h run0 trap.
    Hypothesis M:remains run0.
    Lemma expose prev a q ds ps u b c l:sample prev a q ds ps u b c l ->
      physical q l (Panel.advance (active q a) ps u) /\ wire prev a q ds ps u b c.
    Proof.
      intros [k [w [D [T ->]]]]. split.
      - exact (Panel.join _ _ B H _ _ _ _ _ (Panel.readout _ _ B H _ _ _ _ D) (proj1 T)).
      - exact (proj1 (Panel.service _ _ B H io (load prev a)
          (active q a) ds ps u b c) (ex_intro _ w T)).
    Qed.
    Lemma realize prev a q ds ps u b c:TreeBenchCalls.interlock q a -> wire prev a q ds ps u b c ->
      exists l,sample prev a q ds ps u b c l.
    Proof.
      intros I W. destruct (Panel.launch _ _ B H _ _ I) as [k D].
      destruct (proj2 (Panel.service _ _ B H io (load prev a) (active q a) ds ps u b c) W) as [w T].
      exists (Panel.plus k (Panel.Log ps w)),k,w. exact (conj D (conj T eq_refl)).
    Qed.
    Theorem any q0 l0 q:physical q0 l0 q ->
      clean (board q) (TreeGuardEnd.begin_at (file g)) -> contract q0 l0 q.
    Proof.
      intros P Q ts first prev v l a ds L E D.
      destruct (HostedPast.resumable floor R g h run0 initial B H A trap K M
        _ _ _ _ _ _ _ _ L Q _ _ (HostedTrace.start g h initial A)) as [F [C [x [st [Y I]]]]].
      pose proof (Panel.join _ _ B H _ _ _ _ _ P F) as Z.
      destruct (resolved _ _ _ A E) as [U S].
      destruct (proj2 I a U) as [m [J V]].
      destruct (HostedOpen.observed g h run0 initial A trap K M _ _ _ _ _ _ _ _ I E C J V D)
        as [[ps [u [b [c T]]]] N].
      split;[exact Z|]. split;[exact (HostedTrace.codes _ _ _ _ _ _ _ _ _ _ Y)|].
      exists x,st,m. split;[exact Y|]. split;[exact I|]. split;[exact J|].
      split;[exact S|]. split;[exact V|]. split.
      - exists ps,u,b,c. exact (realize _ _ _ _ _ _ _ _ (TreeBenchCalls.gap_ok _ _ _ _ _ v E C) T).
      - intros rs r s f k G. destruct (expose _ _ _ _ _ _ _ _ _ G) as [W X0].
        exact (conj (Panel.join _ _ B H _ _ _ _ _ Z W) (N _ _ _ _ X0)).
    Qed.
  End Client.
End HostedScope.
