(* SPDX-License-Identifier: Apache-2.0 *)
(* Both branches of the initial function lookup use the same
   host contract. The clock bound applies to a direct host entry.
   A local function can diverge. *)
From WAFER Require Export HostedReturn.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module HostedExecute.
  Local Open Scope N_scope.
  Import HostedEntry HostedState HostedGuard HostedReturn.
  Local Opaque Clock.next Closed.run PowerModel.circuit Sequential.tick.
  Local Notation make:=FrameClock.make.
  Section Client.
    Context {hf:eqtype.Equality.type} (g:@guest hf) (h:host hf).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Local Notation X:=(eqtype.Equality.sort (host_state h)).
    Context (run:Mailbox.handler X) (trap:External.reports X).
    Local Notation io:=(device g h run).
    Local Notation port:=(BoundedPort.monitor run).
    Local Notation eval:=(outcome g h run).
    Hypothesis R:ready g.
    Hypothesis K:service g h run trap.
    Theorem direct a x s m fn d:valid g a -> invocation g a s m ->
      callback g a s fn -> descriptor a m d ->
      exists n z,(n<=130)%nat /\
        Closed.run io n (x,m) Peripheral.Idle PhysicalState.empty=Some z /\
        eval a x s m z /\ used h a z.
    Proof.
      intros T V F D.
      destruct (header _ _ _ _ V) as [cnt [n [top H]]].
      destruct (Launch.entry (rom (cpu g a)) (mut (cpu g a)) _ _ _ _ _ H)
        as [c [J [O [S [A [[C _] _]]]]]].
      pose proof (addressed g a R T) as Index. rewrite <-A in Index.
      assert (Y:NativeCall.arguments m (FrameClock.first c d) (Session.args a))
        by (rewrite (HostedClock.zero _ _ C);exact (arguments _ _ _ _ V)).
      destruct (External.made _ _ _ _ _ _ (heap _ _ _ _ V) Y) as [P Y'].
      pose proof (BoundedPort.transparent _ _ _ _ (K a T)) as G.
      specialize (G x _ s (c Aux) _ (Session.args a) _ _ _ (prepared _ _ _ _ V) P Index F Y').
      rewrite <-(proj2 (HostedClock.base _ _ _ _ D C)) in G.
      destruct (port x (make m c d) (c Aux) (FrameClock.first c d) (FrameClock.height c d))
        as [[[y out] data]|] eqn:Q.
      - destruct G as [u [v [k [limit [L [B [Keep [Z [-> [Ty App]]]]]]]]]].
        destruct (HostedClock.success (cpu g a) port x m a c d y out v k limit
          J O S C A D Ty Q Keep Z) as [es E].
        eexists (HostedClock.elapsed v),_. split;[|split;[exact E|exact (HostedReturn.success g h run a x s m fn c d y out u v es F C L B Ty App)]].
        rewrite HostedClock.cost. destruct v;lia.
      - destruct (HostedClock.refusal (cpu g a) port x m a c d J O S C A D Q)
          as [es [E W]].
        eexists 72%nat,_. split;[lia|]. split;[exact E|].
        exact (HostedReturn.refusal g h run a x s m fn c d es _ F (prepared _ _ _ _ V) P W G).
    Qed.
    Lemma serves a:valid g a -> Journey.service h io Mailbox.wrap true (cpu g a) (Session.result a).
    Proof.
      intro T. exact (External.service h (cpu g a) _ _ (Session.result a)
        (BoundedPort.transparent _ _ _ _ (K a T))).
    Qed.
    Theorem productive a x s m:valid g a -> invocation g a s m ->
      Restriction.productive io (x,m) Peripheral.Idle PhysicalState.empty.
    Proof.
      intros T V. destruct (dispatch g a s m R T V) as [L|[fn [d [F D]]]].
      - exact (Restriction.runnable h io Mailbox.wrap true (cpu g a) _ x s m _ _ (serves _ T) L).
      - destruct (direct a x s m fn d T V F D) as [n [z [_ [E _]]]]. intro k. left. now exists n,z.
    Qed.
    Lemma returns a x s m z:valid g a -> invocation g a s m ->
      dialogue g h run (x,m) z -> eval a x s m z.
    Proof.
      intros T V [ps X0]. destruct (dispatch g a s m R T V) as [L|[fn [d [F D]]]].
      - apply Behavior.specification.
        exact (proj2 (Journey.complete _ _ _ _ _ _ _ _ _ _ _ _ _ (serves _ T)
          (Driver.ready h _ _ _ x _ _ _ _ L)
          (ex_intro _ Sequential.cleared (ex_intro _ ps (conj GateDialogue.cold X0))))).
      - destruct (direct a x s m fn d T V F D) as [n [w [_ [E [B _]]]]].
        rewrite <-GateDialogue.cold in E. now rewrite (Closed.unique _ _ _ _ _ _ X0 _ _ E).
    Qed.
    Theorem checked a x s m z:remains run -> valid g a -> invocation g a s m ->
      GuestAccess.intact m -> Invocation.cycle io (x,m) z ->
      GuestAccess.scoped (snd (Closed.state z)) /\
      exists y u out last,Invocation.result h Mailbox.wrap true (cpu g a) (Session.result a)
        io x s m (Session.args a) (addr g a) z y u out last.
    Proof.
      intros U T V I A.
      destruct (HostedGuard.complete g h run (x,m) z R U I A) as [[W B] D].
      destruct (returns a x s m z T V D) as [y [u [out [last [E [P [Q G]]]]]]].
      split;[exact W|]. exists y,u,out,last. rewrite E in B.
      exact (conj E (conj P (conj Q (conj B G)))).
    Qed.
  End Client.
End HostedExecute.
