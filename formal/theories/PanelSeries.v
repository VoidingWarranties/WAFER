(* SPDX-License-Identifier: Apache-2.0 *)
(* A series may either finish, or leave a live guest ready for
   another call. In the latter case even the final call must return
   to a legal command boundary. *)
From WAFER Require Export PanelTurn.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display TreeBench.
Module PanelSeries.
  Local Open Scope N_scope.
  Local Opaque TreeGuardRun.latch TreeGuardRun.output TreeGuardLink.connected
    TreeGuardEvents.trace GateDialogue.history PowerModel.circuit Sequential.tick
    EchoGuest.reset EchoGuest.prepare TagChoice.next TreeTurns.time.
  Local Notation active:=TreeBenchCalls.active.
  Local Notation advance:=TreeTurns.advance.
  Local Notation ready:=HostModule.ready.
  Import TagChoice.
  Local Notation waiting:=PanelTurn.waiting.
  Local Notation time:=TreeTurns.time.
  Local Notation live:=EchoRam.live.
  Local Notation obs:=EchoCheck.observation.
  Section Layout.
    Context (b:RouteScene.floor) (R:Contact.piece->Contact.piece->Prop).
    Inductive path (again:bool) (g:HostModule.guest):
      option live->state->list obs->option live->state->Panel.log->Prop:=
    | halt prev q:(again=false -> opens g prev) ->
        path again g prev q [] prev q Panel.empty
    | more prev q cmd a ds ps u m c tail out last l k:
        permits g prev cmd a ->
        Forall TreeGuardStore.bounded ds ->
        PanelTurn.guest b R g prev a q ds ps u m (Some c) l ->
        (again=true \/ tail<>[] -> next g a m c=Some (Tagged.idle g (Some m))) ->
        path again g (Some m) (advance (active q a) ps u) tail out last k ->
        path again g prev q (observe g a m c (time g prev a q ds ps)::tail) out last
          (Panel.plus l k).
    Hypothesis B:RouteScene.read b.
    Hypothesis H:Connectivity.interpretation R.
    Theorem contiguous again g prev q rs out last l:path again g prev q rs out last l ->
      Panel.physical b R q l last.
    Proof.
      intros T. induction T as [prev q _|prev q cmd a ds ps u m c tail out last l k A D G U T IH].
      - exact (Panel.silence _ _ B H _).
      - exact (Panel.join _ _ B H _ _ _ _ _
          (PanelTurn.contiguous _ _ B H _ _ _ _ _ _ _ _ _ _ G) IH).
    Qed.
    Theorem pending g prev q rs out last l:path true g prev q rs out last l ->
      TreePending.chain g prev q rs out last.
    Proof.
      intros T. induction T as [prev q _|prev q cmd a ds ps u m c tail out last l k A D G U T IH].
      - exact (TreePending.stop _ _ _).
      - exact (TreePending.run _ _ _ _ _ _ _ _ _ _ _ _ _ A
          (conj D (PanelTurn.wire _ _ B H _ _ _ _ _ _ _ _ _ _ G)) (U (or_introl eq_refl)) IH).
    Qed.
    Theorem finished g prev q rs out last l:path false g prev q rs out last l ->
      TreeGuest.stream g prev q rs last.
    Proof.
      intros T. induction T as [prev q F|prev q cmd a ds ps u m c tail out last l k A D G U T IH].
      - exact (TreeGuest.stop _ _ _ (F eq_refl)).
      - exact (TreeGuest.run _ _ _ _ _ _ _ _ _ _ _ _ A
          (conj D (PanelTurn.wire _ _ B H _ _ _ _ _ _ _ _ _ _ G)) (fun N=>U (or_intror N)) IH).
    Qed.
    Lemma propagate g prev q cmd a ds ps u m c:
      ready g -> waiting g prev q -> permits g prev cmd a -> TreeTurns.phase g prev a q ds ps u m c ->
      next g a m c=Some (Tagged.idle g (Some m)) -> waiting g (Some m) (advance (active q a) ps u).
    Proof.
      intros J W A D N.
      exact (PanelTurn.after _ _ _ _ _ _ J (TreePending.run _ _ _ _ _ _ _ _ _ _ _ _ _ A
        D N (TreePending.stop _ _ _)) W).
    Qed.
    Theorem lift g prev q rs out last:ready g ->
      TreePending.chain g prev q rs out last -> waiting g prev q ->
      exists l,path true g prev q rs out last l.
    Proof.
      intros J T. induction T as [prev q|prev q cmd a ds ps u m c tail out last A V N T IH];intro W.
      - exists Panel.empty. constructor. discriminate.
      - destruct (PanelTurn.encode b R B H g prev a q ds ps u m (Some c)
          (PanelTurn.allowed _ _ _ _ _ W A) (proj2 V)) as [l L].
        destruct (IH (propagate _ _ _ _ _ _ _ _ _ _ J W A V N)) as [k K].
        exists (Panel.plus l k).
        exact (more _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A (proj1 V) L (fun _=>N) K).
    Qed.
    Theorem realize g prev q rs last:ready g ->
      TreeGuest.stream g prev q rs last -> waiting g prev q ->
      exists out l,path false g prev q rs out last l.
    Proof.
      intros J T. induction T as [prev q F|prev q cmd a ds ps u m c tail last A V N T IH];intro W.
      - exists prev,Panel.empty. exact (halt _ _ _ _ (fun _=>F)).
      - destruct (PanelTurn.encode b R B H g prev a q ds ps u m (Some c)
          (PanelTurn.allowed _ _ _ _ _ W A) (proj2 V)) as [l L].
        assert (P:exists out k,path false g (Some m) (advance (active q a) ps u) tail out last k).
        { destruct tail as [|x tail].
          - inversion T as [p v E|];subst. exists (Some m),Panel.empty.
            exact (halt _ _ _ _ (fun _=>E)).
          - exact (IH (propagate _ _ _ _ _ _ _ _ _ _ J W A V (N ltac:(discriminate)))). }
        destruct P as [out [k K]]. exists out,(Panel.plus l k).
        refine (more _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A (proj1 V) L _ K).
        intros [E|E];[discriminate E|exact (N E)].
    Qed.
  End Layout.
End PanelSeries.
