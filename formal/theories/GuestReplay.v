(* SPDX-License-Identifier: Apache-2.0 *)
(* The reference executions here use the unfiltered store. No guest
   capability or firewall check is embedded in this specification. *)
From Sable Require Export GuestEffects TreeEchoWire.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module GuestReplay.
  Local Open Scope N_scope.
  Import HostModule EchoChoice.
  Local Opaque PowerModel.circuit Closed.run EchoGuest.prepare EchoGuest.model
    TreeGuardRun.latch TreeGuardRun.output PhysicalState.empty.
  Local Notation model:=EchoRam.model.
  Local Notation turn:=EchoGuest.turn.
  Local Notation io:=EchoGuest.model.
  Definition execution g prev a (z:Closed.result model):=
    Closed.run (io g) (Closed.clocks z) (EchoGuest.prepare g prev a)
      Peripheral.Idle PhysicalState.empty=Some z.
  Inductive series (g:guest):bool->option model->list turn->Prop:=
  | stop first prev:(first=true -> Binary.start (file g)=None) -> series g first prev []
  | step first prev a (z:Closed.result model) tail:
      permits g first a -> execution g prev a z ->
      (tail<>[] -> Session.may_continue a (Closed.status z)) ->
      series g false (Some (Closed.state z)) tail ->
      series g first prev ((a,z)::tail).
  Theorem observed g a x st m z:ready g -> signature g a ->
    EchoReady.invocation g a st m -> GuestAccess.intact m ->
    Invocation.cycle (io g) (x,m) z ->
    Closed.run (io g) (Closed.clocks z) (x,m) Peripheral.Idle PhysicalState.empty=Some z.
  Proof.
    intros R T I B C. destruct (GuestImage.complete g (x,m) z R B C) as [_ [ps V]].
    assert (F:Frontier.observed (io g) (x,m) Peripheral.Idle PhysicalState.empty z)
      by (exists Sequential.cleared,ps;exact (conj GateDialogue.cold V)).
    destruct (EchoReady.dispatch _ _ _ _ R T I) as [A|K].
    - pose proof (Invocation.service _ _ _ _ _ _ _ (EchoReturn.supports g a)) as D.
      exact (proj1 (Journey.complete EchoHost.service _ _ _ _ _ x _ _ _ _ _ _ D
        (Driver.ready EchoHost.service _ _ _ x _ _ _ _ A) F)).
    - destruct (EchoRoot.completes _ _ _ _ x R T I K) as [c [d [es [_ [_ J]]]]].
      rewrite (Frontier.decided _ _ _ _ _ F _ _ J). exact J.
  Qed.
  Lemma make g a prev z:TreeEchoWire.performs g prev a z ->
    Invocation.cycle (io g) (EchoGuest.prepare g prev a) z.
  Proof.
    intro E. unfold TreeEchoWire.performs in E. rewrite TreePermit.guest in E.
    pose proof (proj2 (GateDialogue.executable _ _ _ _ _ _ Routed.ground PowerInstance.edge
      E (fun _=>false) TreeGuardBus.reset eq_refl) (fun _=>O)) as F.
    exists (fun _=>false),TreeGuardBus.reset. eexists. exact (conj eq_refl F).
  Qed.
  Theorem guarded g first prev ts:ready g -> series g first prev ts ->
    GuestImage.permits prev -> forall x st,EchoHistory.before g prev x st ->
    TreeEchoWire.sequence g first prev ts.
  Proof.
    intros R T. induction T as [first prev N|first prev a z tail K E F _ IH];intros H x st M.
    - constructor. exact N.
    - pose proof (typed_request _ _ _ R K) as A.
      destruct (M _ A) as [m [J I]].
      pose proof (GuestImage.before _ _ _ _ _ _ R A H J I) as B.
      assert (D:TreeEchoWire.performs g prev a z).
      { unfold TreeEchoWire.performs,execution in *. rewrite TreePermit.guest,J.
        rewrite (GuestAccess.runs _ _ (GuestImage.discipline _ R)
          _ (x,m) Peripheral.Idle PhysicalState.empty B Logic.I HeadShape.reset).
        now rewrite <-J. }
      constructor;[exact K|exact D|exact F|].
      pose proof (make _ _ _ _ D) as C. rewrite J in C.
      destruct (GuestService.checked _ _ R _ _ _ _ A I B C) as [[Y _] W].
      destruct (EchoReturn.checked _ _ _ _ _ _ R A I C W) as [y [v [out [last V]]]].
      exact (IH Y _ _ (EchoHistory.advance _ _ _ _ _ _ _ _ _ _ R A V)).
  Qed.
  Theorem realize g ts:ready g -> series g true None ts -> TreeEchoWire.sequence g true None ts.
  Proof.
    intros R T. exact (guarded _ _ _ _ R T I _ _ (EchoHistory.initial _ R)).
  Qed.
End GuestReplay.
