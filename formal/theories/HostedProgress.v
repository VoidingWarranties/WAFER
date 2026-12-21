(* SPDX-License-Identifier: Apache-2.0 *)
(* Every unfinished request has a continuation respecting the Wasm machine, for either kind of entry and any caller-supplied host. *)
From WAFER Require Export HostedExecute GuestProgress.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module HostedProgress.
  Local Open Scope N_scope.
  Import HostedEntry HostedGuard HostedState.
  Import Processor Mirror PhysicalState Peripheral.
  Local Opaque respond observe tick rule_step Clock.next Sequential.tick PowerModel.circuit.
  Local Notation prefix:=Fragments.prefix.
  Local Notation hst:=GateBoot.pins.
  Section Client.
    Context {hf:eqtype.Equality.type} (g:@guest hf) (h:host hf).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Local Notation X:=(eqtype.Equality.sort (host_state h)).
    Local Notation mem:=(X*Snapshot.store)%type.
    Local Notation turn:=(Session.request*Closed.result mem)%type.
    Context (run0:Mailbox.handler X).
    Local Notation io:=(device g h run0).
    Definition consistent a x st m q rst:=
      Behavior.refines h io Mailbox.wrap true (cpu g a) (Session.result a)
        (hst q rst) x st m (Initial.begin_at (Session.args a) (addr g a)).
    Definition result a x st m q rst ps k es u r:=
      prefix io (x,m) Idle (hst q rst ps) k es u r /\
      HostedGuard.safe u /\ HeadShape.cleared r /\
      forall d,Behavior.extension h io Mailbox.wrap true (cpu g a) (Session.result a)
        (hst q rst) x st m (Initial.begin_at (Session.args a) (addr g a)) ps k es u r d.
    Hypothesis A:ready g.
    Context (trap:External.reports X).
    Hypothesis K:service g h run0 trap.
    Hypothesis M:remains run0.
    Theorem refines a (x:X) st m q (rst:inputs):
      HostedEntry.valid g a -> invocation g a st m ->
      Bits.single (rst RstN)=false -> consistent a x st m q rst.
    Proof.
      intros T I B. destruct (dispatch _ _ _ _ A T I) as [L|[fn [d [F D]]]].
      - exact (Behavior.gates h _ _ _ _ _ _ x _ _ _ _ Routed.ground PowerInstance.edge
          (HostedExecute.serves g h run0 trap K _ T) L q rst B).
      - destruct (HostedExecute.direct g h run0 trap A K a x st m fn d T I F D)
          as [n [z [_ [J [Z _]]]]].
        rewrite <-GateDialogue.cold in J. unfold consistent,GateBoot.pins,SiliconExecution.pins. constructor.
        + intros ps w V. rewrite (GateDialogue.reset _ _ _ _ Routed.ground PowerInstance.edge B) in V.
          rewrite (Closed.unique _ _ _ _ _ _ V _ _ J). exact Z.
        + intros ps b events tmp t V s.
          rewrite (GateDialogue.reset _ _ _ _ Routed.ground PowerInstance.edge B) in V.
          destruct (Fragments.remaining _ _ _ _ _ _ _ _ _ V _ _ J) as [_ [j [w [_ [U E]]]]].
          exists (project (Fragments.last Sequential.cleared ps)),j.
          split;[destruct j;[discriminate|lia]|].
          left. exists z. split;[exact Z|]. intro delays.
          rewrite (GateDialogue.reset _ _ _ _ Routed.ground PowerInstance.edge B),Fragments.cat,U.
          eapply Fragments.close;[exact V|]. exact (Closed.realizable _ _ _ _ _ _ E delays _ eq_refl).
    Qed.
    Theorem extends a x st m q (rst:inputs) ps k es u r:
      HostedEntry.valid g a -> invocation g a st m ->
      GuestAccess.intact m -> Bits.single (rst RstN)=false ->
      prefix (Protection.limited false io) (x,m) Idle (hst q rst ps) k es u r ->
      result a x st m q rst ps k es u r.
    Proof.
      intros T I G B V. pose proof (refines a x _ _ q _ T I B) as J.
      assert (D:prefix io (x,m) Idle (hst q rst ps) k es u r /\
        HostedGuard.safe u /\ HeadShape.cleared r).
      { unfold GateBoot.pins,SiliconExecution.pins in V |- *.
        rewrite (GateDialogue.reset _ _ _ _ Routed.ground PowerInstance.edge B) in V |- *.
        exact (GuestProgress.transparent _ _ (HostedGuard.discipline g h run0 A M)
          ps Sequential.cleared (x,m) Idle _ _ _ _ G Logic.I
          ltac:(rewrite GateDialogue.cold;apply HeadShape.reset) V). }
      split;[exact (proj1 D)|]. split;[exact (proj1 (proj2 D))|].
      split;[exact (proj2 (proj2 D))|].
      exact (Behavior.progresses _ _ _ _ _ _ _ _ _ _ _ J _ _ _ _ _ (proj1 D)).
    Qed.
  End Client.
End HostedProgress.
