(* SPDX-License-Identifier: Apache-2.0 *)
(* Two distinct exits from a host service: refusal on the final request
   byte, and a full value stack after the host already committed. *)
From Sable Require Export ReplyState.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine Retire World.
Import Sable.Display.Display.
Module ReplyPath.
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
  Module A:=HostService.
  Module I:=Mailbox.
  Module U:=HostReply.
  Section Physical.
    Context {X:Type} (p:program) (run:I.handler X).
    Local Notation io:=(I.external (rom p) (mut p) run).
    Local Notation route:=(I.route (rom p) (mut p) run).
    Theorem refused x m s j c d :
      R.steps p m s j m c -> ordinary c -> c State=number Call ->
      F.provided m (c Aux) d -> F.room c d -> F.entry d=0 ->
      run x (F.make m c d) (c Aux) (F.first c d) (F.height c d)=None ->
      exists log,Closed.run io (j+43) (I.wrap x m) Peripheral.Idle s=
           Some (Closed.Result (I.wrap x (F.make m c d)) 10 log (j+43)) /\
        In (Peripheral.Failed (I.command_for (c Aux))) log.
    Proof.
      intros P0 O S0 V G Q0 K.
      destruct (A.goto_host (rom p) (mut p) _ _ _ O S0 V G Q0)
        as [t [T0 [X0 [S1 [P1 [A0 [F0 [W0 B0]]]]]]]].
      rewrite <-A0,<-F0,<-W0 in K.
      destruct (I.refused (rom p) (mut p) run _ _ _ X0 S1 P1 K) as [u [T1 [Y E0]]].
      rewrite A0 in T1.
      destruct (I.lift _ _ run x _ _ _ _ _ (join _ _ _ _ _ _ _ _ _ _ P0 T0) ltac:(now rewrite S1)) as [es T2].
      pose proof (Unwind.finish io (I.wrap x (F.make m c d)) _ Y ltac:(lia)) as W0'.
      rewrite E0 in W0'. replace (j+43)%nat with (j+28+14+1)%nat by lia.
      exists ((es++[Peripheral.Failed (I.command_for (c Aux))])++[]).
      split;[exact (Path.completes _ _ _ _ _ _ _ _ _ _ _ (Path.compose T2 T1) W0')|].
      rewrite app_nil_r. apply in_or_app. right;now left.
    Qed.

    Theorem exhausted x m s j c d y out v n top :
      R.steps p m s j m c -> ordinary c -> c State=number Call ->
      F.provided m (c Aux) d -> F.room c d -> F.entry d=0 -> F.result d=T.has v ->
      run x (F.make m c d) (c Aux) (F.first c d) (F.height c d)=Some (y,out,U.answer v) ->
      A.keep (F.make m c d) out -> Launch.bounds out n top ->
      65535<F.first c d+N.of_nat (length (T.vals v)) ->
      let data:=I.reply out (c Aux) (U.answer v) in
      (exists log,Closed.run io (j+87) (I.wrap x m) Peripheral.Idle s=
        Some (Closed.Result (I.wrap y data) 9 log (j+87))) /\
      J.used io (I.wrap x m) s (j+87).
    Proof.
      intros P0 O S0 V G Q0 Ar K L0 Z0 L data.
      destruct (A.goto_host (rom p) (mut p) _ _ _ O S0 V G Q0)
        as [t [T0 [X0 [S1 [P1 [A0 [F0 [W0 B0]]]]]]]].
      rewrite <-A0,<-F0,<-W0 in K.
      destruct (I.accepted (rom p) (mut p) run x _ t y out _ X0 S1 P1 K)
        as [T1 [X1 [S2 [A1 [_ [[_ [F1 [B1 _]]] P2]]]]]].
      set (u:=StackPort.result t) in *.
      destruct (U.returned (rom p) (mut p) out u v n top X1 S2 Z0)
        as [w [T2 [X2 [S3 [Y2 [L2 [J2 [F2 [B2 [C2 P3]]]]]]]]]].
      rewrite A1,A0 in T2. rewrite A0 in T1.
      assert (R0:ReturnClock.linked data w c (T.has v)).
      { split;[exact (proj1 O)|]. split;[lia|].
        unfold data,I.reply. rewrite Snapshot.distinct by lia.
        rewrite L0 by auto. unfold F.make,F.saved. rewrite Ar. apply Snapshot.written. }
      pose proof (U.exhausted (rom p) (mut p) data w c v X2 S3 R0 ltac:(lia) ltac:(lia)
        ltac:(unfold U.room;lia)) as T3.
      destruct (I.lift _ _ run x _ _ _ _ _ (join _ _ _ _ _ _ _ _ _ _ P0 T0) ltac:(now rewrite S1))
        as [es V0].
      destruct (I.lift _ _ run y _ _ _ _ _ T2 ltac:(now rewrite S3)) as [fs V2].
      pose proof (Path.compose (Path.compose V0 T1) V2) as T4.
      split.
      - destruct (Unwind.reported _ _ _ _ _ _ T3 ltac:(lia)) as [ev T5].
        pose proof (Transport.terminal _ _ _ _ _ _ _ _ (I.extends _ _ run y) T5 ltac:(discriminate)) as T6.
        replace (j+87)%nat with (j+28+14+29+(15+1))%nat by lia.
        eexists. exact (Path.completes _ _ _ _ _ _ _ _ _ _ _ T4 T6).
      - do 4 eexists. split;[|split;[exact T4|]]. lia.
        right. pose proof (proj1 (Records.values _ (proj1 X2))).
        destruct v;cbn [T.vals length N.of_nat] in L;lia.
    Qed.
  End Physical.
End ReplyPath.
