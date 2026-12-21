(* SPDX-License-Identifier: Apache-2.0 *)
(* Instantiate the productive refinement with any device preserving
   ordinary transactions and discharging the host-call obligation. *)
From WAFER Require Export Journey Transport.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine Retire World.
Import WAFER.Display.Display.
Module Driver.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module H:=History.
  Module Q:=Focus.
  Module W:=Within.
  Module P:=StackPut.
  Module C:=Trail.
  Module D:=Procedures.
  Module F:=FrameClock.
  Module R:=Runtime.
  Module J:=Journey.
  Module E:=PortExtension.
  Section Execution.
    Context {hf:eqtype.Equality.type} (h:host hf).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Local Notation X:=(eqtype.Equality.sort (host_state h)).
    Context {M:Type} (io:Peripheral.port M) (pack:X->Snapshot.store->M)
      (imports:bool) (p:program) (root:option value_type).
    Local Notation phase:=(J.phase h io pack imports p root).
    Local Notation compatible:=(forall x,E.extends (Snapshot.closed (rom p) (mut p)) io (pack x)).
    Definition answer :=
      forall x st m s es k n c y cs args addr r d fn,
      imports=true -> @D.prepared hf imports p st -> objects p st m ->
      (0<n)%nat -> R.service h x p root st m s es n c y cs args addr r d fn ->
      phase x st m s es k.
    Lemma begin_exec x st m s pt cs :
      @R.invariant hf imports p root st m s pt cs ->
      J.begins h imports p root x st m s (R.view pt cs) (Q.rank pt).
    Proof.
      intro I0. exact (conj (R.prepared _ _ _ _ _ _ _ _ I0)
        (conj (proj1 (R.running _ _ _ _ _ _ _ _ I0)) (Execution.progress h x _ _ _ _ _ _ _ _ I0))).
    Qed.
    Lemma returned x st m s es k n out status last :
      compatible -> @D.prepared hf imports p st ->
      R.stopped p m s n out status -> objects p st out ->
      R.observed p m s n out status root last ->
      (forall outer,Flow.many h x st outer es st outer last) ->
      phase x st m s es k.
    Proof.
      intros A L [log T0] O G V.
      assert (U:status<>10) by (destruct G as [[Z0 _]|[[Z0 _]|[Z0 _]]];lia).
      apply (J.finish _ _ _ _ _ _ _ _ _ _ _ _ (Closed.Result (pack x out) status log n)).
      - exact (Transport.terminal _ _ _ _ _ _ _ _ (A x) T0 U).
      - exists x,st,out,last. split;[reflexivity|]. split;[exact O|]. split;[exact L|]. split.
        + destruct G as [B|[B|[X0 [j [u [tmp [K [[ev P0] F0]]]]]]]].
          * now left.
          * right. now left.
          * right. right. left. split;[exact X0|]. exists j,u,(pack x tmp),ev.
            split;[exact K|]. split;[|exact F0].
            exact (Transport.prefix _ _ _ _ _ _ _ _ _ _ _ _ _ (A x) T0 U K P0).
        + split;[reflexivity|exact (Reductions.silent _ _ _ _ _ _ V)].
    Qed.

    Theorem service :
      compatible -> answer -> J.service h io pack imports p root.
    Proof.
      intros A Y x st m s es k [L [O T0]].
      destruct T0 as [st' out t pt cs n N [log P0] I0 G|
        n out status last E0 V B W0|n c pt cs args addr r d fn H0 N S0].
      - pose proof (begin_exec x _ _ _ _ _ I0) as K.
        destruct (R.running _ _ _ _ _ _ _ _ I0) as [_ [_ [_ B0]]].
        pose proof (Prefix.state _ _ _ (position _ _ _ _ _ _ B0)) as U.
        pose proof (proj2 (E.lift _ _ _ _ _ _ _ _ _ _ _ (A x) P0 ltac:(unfold E.live;now rewrite U))) as T1.
        destruct G as [G|[J0 G]].
        + eapply (J.advance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 1);
            [exact N|exact T1|exact K|split;[reflexivity|now apply Reductions.work]|left;lia].
        + eapply (J.advance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0);
            [exact N|exact T1|exact K|split;[reflexivity|now apply Reductions.silent]|now right].
      - exact (returned _ _ _ _ _ _ _ _ _ _ A L E0 V B W0).
      - exact (Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H0 L O N S0).
    Qed.
    Theorem ready x st m args addr :
      @Initial.ready hf imports p st m args addr root ->
      J.begins h imports p root x st m PhysicalState.empty (Initial.begin_at args addr) 0.
    Proof. intro I0. pose proof I0 as [L O _ _]. exact (conj L (conj O (Initial.start h x _ _ _ _ _ _ _ I0))). Qed.
  End Execution.
  Section ClosedImage.
    Context {hf:eqtype.Equality.type} (h:host hf).
    Definition local_port p := Snapshot.closed (rom p) (mut p).
    Definition attach (_:eqtype.Equality.sort (host_state h)) (m:Snapshot.store) := m.
    Theorem local p root : J.service h (local_port p) attach false p root.
    Proof.
      apply service.
      - intro x. split;intros;assumption.
      - unfold answer. intros. discriminate.
    Qed.
  End ClosedImage.
End Driver.
