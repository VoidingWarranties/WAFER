(* SPDX-License-Identifier: Apache-2.0 *)
(* Lift total storage service and the resource-aware reduction theorem
   across every handoff in one guarded generation. *)
From Sable Require Export GuestReplay TreeEchoSchedule EchoCheck.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module TreeEffects.
  Local Open Scope N_scope.
  Local Opaque TreeGuardRun.restore TreeGuardRun.latch TreeGuardRun.output.
  Import HostModule EchoChoice TreeGuardSession.
  Local Notation clean:=TreeGuardPhase.clean.
  Theorem observed g first prev q ts last:HostModule.ready g ->
    TreeEchoSchedule.series g first prev q ts last ->
    clean q (begin_at (file g) first) -> GuestImage.permits prev ->
    forall x s,EchoHistory.before g prev x s -> GuestReplay.series g first prev ts /\
      exists y v,GuestEffects.history g prev x s ts y v.
  Proof.
    intros R T. induction T as [first prev q N|
      first prev q a l r t u z tail last K L C G T IH];intros Q M x s H.
    - split;[constructor;exact N|]. exists x,s. constructor.
    - pose proof (typed_request _ _ _ R K) as E.
      destruct (H a E) as [m [J I]]. rewrite J in C.
      pose proof (TreeEchoSchedule.productive _ x _ _ _ R E I) as P.
      destruct (TreeGuardEnd.finish _ _ _ _ (run a) (launch _ _ _ _ _ _ _ _ _ K Q L) P _ _ C)
        as [F [D _]].
      rewrite (private a) in F.
      pose proof (TreeGuardSystem.implements _ _ _ _ (TreeGuardSystem.connection _ false _ P) F) as W.
      pose proof (GuestImage.before _ _ _ _ _ _ R E M J I) as B.
      destruct (GuestService.checked _ _ R _ _ _ _ E I B W) as [[A _] Y].
      destruct (EchoReturn.checked g a s m x z R E I W Y) as [y [v [out [end0 V]]]].
      assert (Z:GuestReplay.series g false (Some (Closed.state z)) tail /\
        exists w b,GuestEffects.history g (Some (Closed.state z)) y v tail w b).
      { destruct tail as [|t0 tail].
        - split;[constructor;discriminate|]. exists y,v. constructor.
        - change (clean u (Handoff.next (engine a) (TreeGuardPhase.exit (Closed.status z)))) in D.
          rewrite (resume _ _ (G ltac:(discriminate))) in D.
          exact (IH D A _ _ (EchoHistory.advance _ _ _ _ _ _ _ _ _ _ R E V)). }
      destruct Z as [T0 [w [b U]]]. split.
      { constructor;[exact K| |exact G|exact T0]. unfold GuestReplay.execution. rewrite J.
        exact (GuestReplay.observed _ _ _ _ _ _ R E I B W). }
      exists w,b.
      eapply GuestEffects.step;[exact J|exact (resolved _ _ _ R K)|exact I|
        exact (GuestEffects.result _ _ _ _ _ _ _ _ _ _ Y V)|].
      pose proof (proj1 V) as X. change (@Closed.state EchoRam.model z=(y,out)) in X.
      now rewrite X in U |- *.
  Qed.
  Theorem chain g first prev q ts last:HostModule.ready g ->
    TreeEchoSchedule.series g first prev q ts last ->
    clean q (begin_at (file g) first) -> GuestImage.permits prev ->
    forall x s,EchoHistory.before g prev x s -> exists y v,GuestEffects.history g prev x s ts y v.
  Proof.
    intros R T Q M x s H. exact (proj2 (observed _ _ _ _ _ _ R T Q M x s H)).
  Qed.
  Definition allowed (o:EchoCheck.observation):=EchoCheck.status o<=7 \/ EchoCheck.status o=9.
  Theorem replies g prev x s ts y v:GuestEffects.history g prev x s ts y v ->
    Forall allowed (map EchoCheck.output ts).
  Proof.
    intro J. apply Forall_map. exact (GuestEffects.codes _ _ _ _ _ _ _ J).
  Qed.
End TreeEffects.
