(* SPDX-License-Identifier: Apache-2.0 *)
(* A list of completed transactions from the pins to a runnable prefix. Each transaction uses the preceding state and the actual delay list. *)
From WAFER Require Export HostedOpen HostedPanel.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module HostedPast.
  Local Open Scope N_scope.
  Import HostedEntry HostedGuard TreeBench.
  Local Opaque PowerModel.circuit TreeGuardRun.latch TreeGuardRun.output
    Session.prepare GateDialogue.history TreeGuardSession.initialize.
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
    Inductive running:bool->option mem->state->list turn->bool->option mem->state->Panel.log->Prop:=
    | idle first prev q:running first prev q [] first prev q Panel.empty
    | issue_request first prev q a z ds v ts next out last l k:
        accept g first a -> Session.may_continue a (Closed.status z) ->
        Forall TreeGuardStore.bounded ds ->
        PanelBus.edge floor R io (load prev a) q a ds z v l ->
        running false (Some (Closed.state z)) v ts next out last k ->
        running first prev q ((a,z)::ts) next out last (Panel.plus l k).
    Hypothesis B:RouteScene.read floor.
    Hypothesis H:Connectivity.interpretation R.
    Hypothesis A:HostedEntry.ready g.
    Context (trap:External.reports X).
    Hypothesis K:service g h run0 trap.
    Hypothesis M:remains run0.
    Theorem resumable first prev q ts next out last l:running first prev q ts next out last l ->
      clean (board q) (TreeGuardSession.begin_at (file g) first) ->
      forall x s,before prev x s ->
      physical q l last /\ clean (board last) (TreeGuardSession.begin_at (file g) next) /\
      exists y t,history prev x s ts y t /\ before out y t.
    Proof.
      intro P. induction P as [first prev q|first prev q a z ds v ts next out last l k E G D C U IH];
        intros Q x s J.
      - split;[exact (Panel.silence _ _ B H _)|]. split;[exact Q|].
        exists x,s. split;[constructor|exact J].
      - pose proof (PanelBus.run _ _ _ B H _ _ _ _ _ _ _ C) as W.
        pose proof (TreeBench.physical _ _ _ _ _ _ D W) as Y.
        change (TreeGuardEnd.actual io (load prev a) (board (active q a)) (board v) z) in Y.
        rewrite TreeBenchCalls.selected in Y.
        destruct (HostedTrace.finish g h run0 initial A trap K M _ _ _ _ _ _ _ _ _ _ _
          J E Q (TreeBenchCalls.request a q) Y)
          as [[L _] [m [y [u [dst [end0 [F [V [N [Z Next]]]]]]]]]].
        rewrite (TreeGuardSession.resume _ _ G) in L.
        destruct (IH L y u Next) as [P [R0 [w [r [S0 I]]]]].
        split;[exact (Panel.join _ _ B H _ _ _ _ _ (PanelBus.contiguous _ _ _ B H _ _ _ _ _ _ _ C) P)|].
        split;[exact R0|]. exists w,r. split;[|exact I].
        eapply HostedTrace.step;[exact F|exact V|exact N|exact Z|exact S0].
    Qed.
  End Client.
End HostedPast.
