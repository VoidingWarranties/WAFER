(* SPDX-License-Identifier: Apache-2.0 *)
(* A running call need never halt. Every prefix of its guarded pin
   traffic is also an unfiltered prefix and can be extended through
   termination or through any requested number of Wasm reductions. *)
From Sable Require Export GuestService EchoReturn.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Import Processor Mirror PhysicalState Peripheral.
Module GuestProgress.
  Local Open Scope N_scope.
  Local Opaque respond observe tick rule_step Clock.next Sequential.tick PowerModel.circuit.
  Import HostModule EchoChoice.
  Local Notation h:=EchoHost.service.
  Local Notation prefix:=Fragments.prefix.
  Theorem transparent {M:Type} (io:port M) (P:M->Prop) (D:GuestAccess.disciplined io P)
    ps b m l k es u r:P m -> HeadShape.cleared l -> HeadShape.safe (project b) ->
    prefix (Protection.limited false io) m l (Closed.history b ps) k es u r ->
    prefix io m l (Closed.history b ps) k es u r /\ P u /\ HeadShape.cleared r.
  Proof.
    revert b m l k es. induction ps as [|p ps IH];intros b m l k es K H S0 V.
    { change (prefix (Protection.limited false io) m l [] k es u r) in V. inversion V;subst. split;[constructor|now split]. }
    rewrite Closed.head in V |- *.
    inversion V as [|m0 l0 w b0 c0 e y zs hs h0 ev o r0 A F|m0 l0 w p0 hs h0 ev o r0 W Y G F];subst.
    - rewrite (GuestAccess.identical _ _ D _ _ _ K H) in A.
      pose proof (BoundedPort.preserves _ _ _ _ _ _ _ _ _ _ (GuestAccess.stable _ _ D) K A) as U.
      pose proof (HeadShape.step _ _ _ _ _ _ _ _ _ S0 H A) as R.
      destruct (IH (rule_step b (Cycle.pads b0 c0)) _ _ _ _ U R ltac:(rewrite <-PhysicalState.next;apply HeadShape.cycle,S0) F)
        as [T Z]. split;[eapply Fragments.take;[exact A|exact T]|exact Z].
    - destruct (IH (rule_step b p) _ _ _ _ K H ltac:(rewrite <-PhysicalState.next;apply HeadShape.cycle,S0) F)
        as [T Z]. split;[eapply Fragments.hold;eassumption|exact Z].
  Qed.
  Local Notation hst:=GateBoot.pins.
  Local Notation io:=EchoGuest.model.
  Definition consistent g a x st m q rst:=
    Behavior.refines h (io g) Mailbox.wrap true (cpu g a) (Session.result a)
      (hst q rst) x st m (Initial.begin_at (Session.args a) (addr g a)).
  Theorem refines g a (x:EchoRam.log) st m q (rst:inputs):
    HostModule.ready g -> signature g a -> EchoReady.invocation g a st m ->
    Bits.single (rst RstN)=false -> consistent g a x st m q rst.
  Proof.
    intros R T I B. destruct (EchoReady.dispatch _ _ _ _ R T I) as [A|K].
    - exact (Behavior.gates h _ _ _ _ _ _ x _ _ _ _ Routed.ground PowerInstance.edge
        (Invocation.service _ _ _ _ _ _ _ (EchoReturn.supports g a)) A q rst B).
    - destruct (EchoRoot.completes _ _ _ _ x R T I K) as [c [d [log [C [_ J]]]]].
      pose proof (EchoReturn.meaning _ _ _ _ x c d log I K C) as Y.
      destruct Y as [E [O [P [_ [M F]]]]].
      set (z:=EchoRoot.result a x (EchoRoot.output a m c d) log) in *.
      assert (Z:Behavior.outcome h (io g) Mailbox.wrap true (cpu g a) (Session.result a)
        x st m (Initial.begin_at (Session.args a) (addr g a)) z).
      { eexists _,_,_,_. exact (conj E (conj O (conj P (conj M F)))). }
      rewrite <-GateDialogue.cold in J. unfold consistent,GateBoot.pins,SiliconExecution.pins. constructor.
      + intros ps w V. rewrite (GateDialogue.reset _ _ _ _ Routed.ground PowerInstance.edge B) in V.
        rewrite (Closed.unique _ _ _ _ _ _ V _ _ J). exact Z.
      + intros ps n events tmp t V s.
        rewrite (GateDialogue.reset _ _ _ _ Routed.ground PowerInstance.edge B) in V.
        destruct (Fragments.remaining _ _ _ _ _ _ _ _ _ V _ _ J) as [_ [j [w [_ [U D]]]]].
        exists (project (Fragments.last Sequential.cleared ps)),j.
        split;[destruct j;[discriminate|lia]|].
        left. exists z. split;[exact Z|]. intro delays.
        rewrite (GateDialogue.reset _ _ _ _ Routed.ground PowerInstance.edge B),Fragments.cat,U.
        eapply Fragments.close;[exact V|]. exact (Closed.realizable _ _ _ _ _ _ D delays _ eq_refl).
  Qed.
  Definition prefix_result g a x st m q rst ps k es u r:=
    prefix (io g) (x,m) Idle (hst q rst ps) k es u r /\
    GuestImage.valid u /\ HeadShape.cleared r /\
    forall d,Behavior.extension h (io g) Mailbox.wrap true (cpu g a) (Session.result a)
      (hst q rst) x st m (Initial.begin_at (Session.args a) (addr g a)) ps k es u r d.
  Theorem extends g a x st m q (rst:inputs) ps k es u r:
    HostModule.ready g -> signature g a -> EchoReady.invocation g a st m ->
    GuestAccess.intact m -> Bits.single (rst RstN)=false ->
    prefix (Protection.limited false (io g)) (x,m) Idle (hst q rst ps) k es u r ->
    prefix_result g a x st m q rst ps k es u r.
  Proof.
    intros R T I K B V. pose proof (refines g a x _ _ q _ R T I B) as J.
    assert (D:prefix (io g) (x,m) Idle (hst q rst ps) k es u r /\
      GuestImage.valid u /\ HeadShape.cleared r).
    { unfold GateBoot.pins,SiliconExecution.pins in V |- *.
      rewrite (GateDialogue.reset _ _ _ _ Routed.ground PowerInstance.edge B) in V |- *.
      exact (transparent _ _ (GuestImage.discipline _ R) ps Sequential.cleared (x,m) Idle _ _ _ _ K Logic.I
        ltac:(rewrite GateDialogue.cold;apply HeadShape.reset) V). }
    split;[exact (proj1 D)|]. split;[exact (proj1 (proj2 D))|].
    split;[exact (proj2 (proj2 D))|].
    exact (Behavior.progresses _ _ _ _ _ _ _ _ _ _ _ J _ _ _ _ _ (proj1 D)).
  Qed.
End GuestProgress.
