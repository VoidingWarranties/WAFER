(* SPDX-License-Identifier: Apache-2.0 *)
(* The same interface admits finite samples at an arbitrary pulse, including samples ending on a refused service. Reconstruct the transaction log from the observed bus. *)
From Sable Require Export HostedTrace HostedProgress.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module HostedOpen.
  Local Open Scope N_scope.
  Import HostedEntry HostedState HostedGuard TreeBench.
  Local Opaque TreeGuardRun.restore TreeGuardRun.latch TreeGuardRun.output
    Sequential.tick PowerModel.circuit Session.prepare TreeGuardLink.connected
    TreeGuardEvents.trace TreeGuardSession.initialize TreeGuardSession.engine.
  Local Notation engine:=TreeGuardSession.engine.
  Local Notation reset:=TreeGuardBus.reset.
  Local Notation active:=TreeBenchCalls.active.
  Local Notation gap:=TreeBenchCalls.gap.
  Section Client.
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
    Definition wire prev a q ds ps u b code:=
      TreeGuardFabric.circuit io (load prev a) (board (active q a)) PowerModel.circuit
        (chip (gap q a)) reset ds ps u b code.
    Definition facts a x st m q ds ps u b:=
      exists s r k es,
        TreeGuardPhase.linked u (engine a) s /\ TreePacketState.represents s r /\
        (TreeGuardTrace.turns (map TreeGuardStore.noise ds)<=k<=length ds)%nat /\
        HostedProgress.result g h run0 a x st m (chip (gap q a)) reset ps k es b r.
    Definition reply a x st m q ds ps u b v:=
      exists z,Closed.status z=v /\ Closed.state z=b /\
        TreeGuardEvents.trace io (board (active q a)) (x,m) ds
          (GateBoot.pins (chip (gap q a)) reset ps)=Some z /\
        TreeGuardLink.committed (engine a) u v /\
        exists y t out last,HostedTrace.applies g h run0 a x st m z y t out last /\
          before (Some b) y t.
    Definition answer a x st m q ds ps u b c:=
      match c with
      | None=>facts a x st m q ds ps u b
      | Some v=>reply a x st m q ds ps u b v
      end.
    Hypothesis A:HostedEntry.ready g.
    Context (trap:External.reports X).
    Hypothesis K:service g h run0 trap.
    Hypothesis M:remains run0.
    Theorem observed prev first x st m a q ds:
      before prev x st -> accept g first a ->
      TreeGuardPhase.clean (board q) (TreeGuardSession.begin_at (file g) first) ->
      load prev a=(x,m) -> invocation g a st m -> Forall TreeGuardStore.bounded ds ->
      (exists ps u b c,wire prev a q ds ps u b c) /\
      forall ps u b c,wire prev a q ds ps u b c -> answer a x st m q ds ps u b c.
    Proof.
      intros W E Z J I B.
      pose proof (proj1 (resolved _ _ _ A E)) as T.
      pose proof (HostedTrace.pending g h initial A _ _ _ _ _ W T J I) as U.
      pose proof (HostedExecute.productive g h run0 trap A K _ x _ _ T I) as P.
      pose proof (proj2 (proj2 (proj2 (TreeBenchCalls.gap_ok _ _ _ _ _ q E Z)))) as Q.
      destruct (TreeGuardFabric.behavior io (engine a) (x,m) _
        _ (chip (gap q a)) reset ds Routed.ground PowerInstance.edge eq_refl
        (TreeGuardSession.run a) Q B P) as [C Y].
      unfold wire. rewrite J. split;[exact C|]. intros ps u b c F.
      destruct (Y ps u b c F) as [[|z|s out k es] [L [G D]]];[contradiction| |].
      - destruct G as [-> [-> H]].
        assert (N:TreeGuardStore.connections (GateBoot.pins (chip (gap q a)) reset ps)).
        { unfold GateBoot.pins,SiliconExecution.pins.
          rewrite (GateDialogue.reset _ (chip (gap q a)) reset ps Routed.ground PowerInstance.edge eq_refl).
          apply TreeGuardStore.history. }
        pose proof (TreeGuardEvents.replay _ _ (TreeGuardSession.run a) _ _ _ _ _ L
          ltac:(discriminate) N _ _ Q B eq_refl) as R.
        assert (V:TreeGuardEnd.actual io (load prev a) (board (active q a)) u z).
        { rewrite J. exists (chip (gap q a)),ds,ps. exact (conj B (conj F R)). }
        rewrite TreeBenchCalls.selected in V.
        destruct (HostedTrace.finish g h run0 initial A trap K M _ _ _ _ _ _ _ _ _ _ _
          W E Z (TreeBenchCalls.request a q) V)
          as [_ [w [y [t [e [last [S [_ [_ [O0 G]]]]]]]]]].
        rewrite J in S. injection S as <-.
        exists z. split;[reflexivity|]. split;[reflexivity|]. split;[exact R|]. split;[exact H|].
        now exists y,t,e,last.
      - destruct G as [-> [-> H]]. destruct D as [r [R D]].
        destruct (TreeGuardTrace.accounting _ _ _ _ _ _ _ L) as [_ N].
        rewrite map_length in N. rewrite TreeGuardSession.private in D.
        exists s,r,k,es. split;[exact H|]. split;[exact R|]. split;[exact N|].
        exact (HostedProgress.extends g h run0 A trap K M _ _ _ _ _ reset _ _ _ _ _ T I U eq_refl D).
    Qed.
  End Client.
End HostedOpen.
