(* SPDX-License-Identifier: Apache-2.0 *)
(* A fair schedule is chosen before constructing any of the device
   intervals. Keep the pulse train, measured clocks and resulting RAM
   of each turn in the very same path that supplies the observations. *)
From WAFER Require Export PanelSeries.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display TreeBench.
Module PanelSchedule.
  Local Open Scope N_scope.
  Local Opaque TreeGuardRun.latch TreeGuardRun.output TreeGuardLink.connected
    TreeGuardEvents.trace GateDialogue.history PowerModel.circuit Sequential.tick
    EchoGuest.reset EchoGuest.prepare TagChoice.next TreeTurns.time.
  Local Notation active:=TreeBenchCalls.active.
  Local Notation advance:=TreeTurns.advance.
  Local Notation ready:=HostModule.ready.
  Import TagChoice TreeTurns.
  Local Notation first:=EchoStation.first.
  Local Notation live:=EchoRam.live.
  Local Notation turn:=EchoGuest.turn.
  Local Notation outputs:=(map EchoCheck.output).
  Section Layout.
    Context (b:RouteScene.floor) (R:Contact.piece->Contact.piece->Prop).
    Inductive witness (g:HostModule.guest) (d:TreeBenchCalls.timing):
      nat->option live->state->list turn->option live->state->Panel.log->Prop:=
    | stop i prev q:witness g d i prev q [] prev q Panel.empty
    | step i prev q a (z:Closed.result EchoRam.model) ps u m tail out last l k:
        PanelTurn.guest b R g prev a q (d i (Closed.clocks z)) ps u m (Some (Closed.status z)) l ->
        time g prev a q (d i (Closed.clocks z)) ps=N.of_nat (Closed.clocks z) ->
        EchoRam.paired m (Closed.state z) ->
        witness g d (S i) (Some m) (advance (active q a) ps u) tail out last k ->
        witness g d i prev q ((a,z)::tail) out last (Panel.plus l k).
    Hypothesis B:RouteScene.read b.
    Hypothesis H:Connectivity.interpretation R.
    Theorem replay g d f original ts:ready g -> TreeBenchCalls.fair d ->
      TreeEchoWire.sequence g f original ts -> forall i prev q last,first prev=f ->
        RamPort.both EchoRam.paired prev original ->
        TreeEchoWire.wired g d i original q ts last ->
        exists out l,witness g d i prev q ts out last l /\
          PanelSeries.path b R false g prev q (outputs ts) out last l.
    Proof.
      intros J D E. induction E as [f original N|f original a z tail K E M C IH];
        intros i prev q last <- P W.
      - inversion W;subst. exists prev,Panel.empty. split;constructor. intro _X.
        apply publication. unfold EchoChoice.mandatory. destruct (first prev) eqn:F;[|reflexivity].
        apply Entry.absent. now apply N.
      - inversion W as [|j o w a0 z0 v rest t T U G V];subst.
        destruct (TreeTurns.encode g prev a q _ _ _ _ J P (proj1 (D i _)) U)
          as [ps [m [X [Y [A Z]]]]].
        pose proof (proj2 (launch _ _ _ _) (EchoChoice.picked _ _ _ J K)) as L.
        destruct (PanelTurn.encode _ _ B H g prev a q (d i (Closed.clocks z)) ps
          (board v) m (Some (Closed.status z)) T (proj2 X)) as [l Q].
        destruct (IH (S i) (Some m) v last eq_refl Y V) as [out [k [F S0]]].
        exists out,(Panel.plus l k). split.
        + refine (step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Z Y _).
          rewrite A. exact F.
        + change (time g prev a q (d i (Closed.clocks z)) ps=N.of_nat (Closed.clocks z)) in Z.
          rewrite map_cons. rewrite <-(visible _ _ _ _ _ _ _ L Y Z).
          eapply PanelSeries.more;[exact L|exact (proj1 X)|exact Q| |].
          * intros [W0|W0];[discriminate W0|]. apply again,M. intro O. subst tail. contradiction.
          * rewrite A. exact S0.
    Qed.
  End Layout.
End PanelSchedule.
