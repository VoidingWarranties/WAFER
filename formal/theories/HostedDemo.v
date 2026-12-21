(* SPDX-License-Identifier: Apache-2.0 *)
(* Exercise the general contract with a concrete host, a directly imported start, a re-export, indirect calls, traps and persistent effects. *)
From WAFER Require Export HostedSystem TreeExamples.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module HostedDemo.
  Local Open Scope N_scope.
  Import HostModule.
  Local Notation h:=EchoHost.service.
  Definition view g:=@HostedEntry.Guest EchoHost.hf (initial g) (code g) (file g)
    (imports g) (exports g) (bindings g).
  Lemma active g:ready g -> HostedEntry.ready (view g).
  Proof.
    intro R. exact (HostedEntry.installed h [] _ (directory g) Receipt.cap _ _ _ _ _
      (Instantiate.built (initial g) (ast g) (bindings g)) (accepted _ R) (fits _ R)).
  Qed.
  Theorem service g:HostedGuard.service (view g) h (handle g) EchoContract.failed.
  Proof. intros a _. exact (HostModule.service g (Session.index a) (Session.args a)). Qed.
  Theorem private g:HostedGuard.remains (handle g).
  Proof.
    intros x m i l k y u v B H.
    destruct (EchoReply.selection _ _ _ _ _ _ _ _ _ _ H) as [_ [<- _]]. exact B.
  Qed.
  Lemma echo g:HostedGuard.device (view g) h (handle g)=EchoGuest.model g.
  Proof.
    assert (H:BoundedPort.monitor (handle g)=handle g)
      by exact (EchoContract.identity (machine g O [])).
    change (Mailbox.external (code g) (EchoGuest.mutable g) (BoundedPort.monitor (handle g))=EchoGuest.model g).
    rewrite H. reflexivity.
  Qed.
  Local Opaque Closed.run EchoGuest.prepare Session.prepare.
  Lemma use g first prev ts:TreeEchoWire.sequence g first prev ts ->
    HostedCalls.sequence (view g) h (handle g) [] first prev ts.
  Proof.
    induction 1 as [first prev H|first prev a z ts A E L T IH].
    - constructor. exact H.
    - econstructor;[exact A| |exact L|exact IH].
      unfold TreeBenchCalls.performs. rewrite echo. exact E.
  Qed.
  Theorem callbacks:exists g us ts,
    EchoProof.input EchoEdges.hosted g us /\
    HostedEntry.ready (view g) /\
    HostedGuard.service (view g) h (handle g) EchoContract.failed /\
    HostedGuard.remains (handle g) /\
    HostedCalls.sequence (view g) h (handle g) [] true None ts /\
    map EchoCheck.output ts=EchoEdges.traffic.
  Proof.
    destruct EchoEdges.callbacks as [g [us [ts [P [_ [T [E _]]]]]]].
    exists g,us,ts. exact (conj P (conj (active _ (proj1 P)) (conj (service g)
      (conj (private g) (conj (use _ _ _ _ (TreePilot.transfer _ _ _ _ T)) E))))).
  Qed.
End HostedDemo.
