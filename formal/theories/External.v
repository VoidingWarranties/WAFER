(* SPDX-License-Identifier: Apache-2.0 *)
(* An external handler may change shared objects, return or refuse.
   On refusal the handler's own report distinguishes an application
   trap without effects from transport failure. The wire code is 10. *)
From Sable Require Export ReplyPath.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine Retire World.
Import Sable.Display.Display.
Module External.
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
  Definition reports X := X -> Snapshot.store -> N -> N -> N -> bool.
  Lemma made {Y0} p (st:store_record Y0) m c d vs :
    objects p st m -> NativeCall.arguments m (F.first c d) vs ->
    objects p st (F.make m c d) /\ NativeCall.arguments (F.make m c d) (F.first c d) vs.
  Proof.
    intros O K. split.
    - exact (objects_scratch _ _ _ _ O (scratch_write _ _ _ _ (or_intror eq_refl))).
    - intros j v V. unfold F.make. rewrite Snapshot.distinct by lia. now apply K.
  Qed.
  Section Semantics.
    Context {hf:eqtype.Equality.type} (h:host hf).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Local Notation X:=(eqtype.Equality.sort (host_state h)).
    Context (p:program) (run:I.handler X).
    Local Notation io:=(I.external (rom p) (mut p) run).
    Local Notation phase:=(J.phase h io I.wrap true p).
    Definition contract (trap:reports X) :=
      forall x snap st idx fp args addr r fn,
      @D.prepared hf true p st -> objects p st snap ->
      nth_error (inst_funcs (inst p)) (N.to_nat idx)=Some addr ->
      nth_error (s_funcs st) addr=Some (FC_func_host (Callback.signature args r) fn) ->
      NativeCall.arguments snap fp args ->
      match run x snap idx fp (fp+H.len args) with
      | Some (y,out,data)=>exists st' v n top,
          @D.prepared hf true p st' /\ objects p st' out /\ A.keep snap out /\
          Launch.bounds out n top /\ data=U.answer v /\ S.types (T.vals v)=sigs r /\
          @host_application hf h x st (Callback.signature args r) fn args y
            (Some (st',result_values (T.vals v)))
      | None=>trap x snap idx fp (fp+H.len args)=true ->
          @host_application hf h x st (Callback.signature args r) fn args x (Some (st,result_trap))
      end.
    Lemma full root x st m s es k j c d :
      @D.prepared hf true p st -> objects p st m -> R.steps p m s j m c ->
      ordinary c -> c State=number Call -> F.provided m (c Aux) d ->
      F.args d<=F.height c d -> F.full c d=true ->
      phase root x st m s es k.
    Proof.
      intros L O P0 X0 S0 D0 H0 G.
      pose proof (F.call_frame (rom p) (mut p) _ _ _ X0 S0 D0) as V. rewrite G in V.
      pose proof (Unwind.reported _ _ _ _ _ _ V ltac:(lia)) as K.
      pose proof (R.extend _ _ _ _ _ _ _ _ _ P0 K) as W0.
      eapply Driver.returned;[exact (I.extends _ _ run)|exact L|exact W0|exact O| |].
      - right. right. split;[reflexivity|]. exists j,c,m. split;[lia|]. split;[exact P0|].
        left. apply N.eqb_eq. unfold F.full in G.
        destruct (c CP =? 32767);[reflexivity|]. cbn [orb] in G.
        unfold F.height in H0. destruct (c CP =? 0);[discriminate|].
        cbn [negb andb] in G. apply N.ltb_lt in G;lia.
      - intro f. left. repeat split.
    Qed.

    Lemma refusal root x st m s es k j c d :
      @D.prepared hf true p st -> objects p st (F.make m c d) ->
      R.steps p m s j m c -> ordinary c -> c State=number Call ->
      F.provided m (c Aux) d -> F.room c d -> F.entry d=0 ->
      run x (F.make m c d) (c Aux) (F.first c d) (F.height c d)=None ->
      (exists last,J.covers h true 0 x st es x st last) ->
      phase root x st m s es k.
    Proof.
      intros L O P0 X0 S0 D0 G Q0 Y [last K].
      destruct (ReplyPath.refused _ run _ _ _ _ _ _ P0 X0 S0 D0 G Q0 Y) as [log [T0 B0]].
      apply (J.finish _ _ _ _ _ _ _ _ _ _ _ _
        (Closed.Result (I.wrap x (F.make m c d)) 10 log (j+43)));[exact T0|].
      exists x,st,(F.make m c d),last. split;[reflexivity|]. split;[exact O|].
      split;[exact L|]. split;[|exact K]. right. right. right.
      split;[reflexivity|]. split;[reflexivity|]. exists (I.command_for (c Aux)). now split.
    Qed.
    Theorem supplied root x st m s es k j c pt cs args addr r d fn y out st' v n top :
      R.service h x p root st m s es j c pt cs args addr r d fn ->
      F.provided m (c Aux) d -> F.room c d -> F.first c d=W.bound c pt ->
      run x (F.make m c d) (c Aux) (F.first c d) (F.height c d)=Some (y,out,U.answer v) ->
      @D.prepared hf true p st' -> objects p st' out -> A.keep (F.make m c d) out ->
      Launch.bounds out n top -> S.types (T.vals v)=sigs r ->
      @host_application hf h x st (Callback.signature args r) fn args y
        (Some (st',result_values (T.vals v))) ->
      phase root x st m s es k.
    Proof.
      intros [V0 _ Target _ _ Ar Q0 _ Ag Root G0] D0 G F0 Y L O K Z0 Ty App.
      pose proof V0 as [[P0 X0 S0 _ _ _ _ _] _].
      pose proof (Callback.returns _ _ _ _ _ _ _ _ _ _ _ _ _ G0 Target App) as Spec.
      rewrite <-(Leave.arity _ _ Ty) in Ar.
      destruct (N.le_gt_cases (F.first c d+N.of_nat (length (T.vals v))) 65535) as [U0|U0].
      - destruct (A.success (rom p) (mut p) run _ _ _ _ _ _ _ _ _ X0 S0 D0 G Q0 Ar Y K Z0 U0)
          as [t [T1 G1]].
        pose proof (ReplyState.resumed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          V0 Ag Root F0 L O G1 Z0 K Ty) as Inv.
        pose proof (I.lift _ _ run x _ _ _ _ _ P0 ltac:(now rewrite S0)) as T0.
        destruct (I.join _ _ _ _ _ _ _ _ _ _ _ _ _ _ T0 T1) as [log T2].
        eapply J.advance;[|exact T2|exact (Driver.begin_exec h _ _ _ y _ _ _ _ _ Inv)|exact Spec|left;lia].
        unfold A.fuel. lia.
      - destruct (ReplyPath.exhausted _ run _ _ _ _ _ _ _ _ _ _ _ P0 X0 S0 D0 G Q0 Ar Y K Z0 U0)
          as [[log T1] Cap].
        apply (J.finish _ _ _ _ _ _ _ _ _ _ _ _
          (Closed.Result (I.wrap y (I.reply out (c Aux) (U.answer v))) 9 log (j+87)));[exact T1|].
        exists y,st',(I.reply out (c Aux) (U.answer v)),(R.view (Q.resume pt (T.vals v)) cs).
        split;[reflexivity|]. split;[now apply ReplyState.reply|]. split;[exact L|]. split.
        + right. right. left. now split.
        + split;[discriminate|]. eapply Reductions.weaker;[|exact (proj2 Spec)]. lia.
    Qed.

    Theorem answer trap root :
      contract trap -> Driver.answer h io I.wrap true p root.
    Proof.
      intros App x st m s es k j c pt cs args addr r d fn _ L O N V.
      pose proof V as [V0 [Index _] Target Desc Count _ Q0 _ _ _ G0].
      pose proof V0 as [[P0 X0 S0 _ _ _ _ _] _].
      pose proof (D.provided _ _ _ _ (layout _ _ _ O) Desc) as D0.
      destruct (Enter.request _ _ _ _ _ _ _ _ d V0) as [Height Args].
      unfold H.len in Count. rewrite map_length in Count.
      assert (Size:F.args d<=F.height c d) by (unfold H.len in *;lia).
      destruct (F.full c d) eqn:E0.
      { exact (full _ _ _ _ _ _ _ _ _ _ L O P0 X0 S0 D0 Size E0). }
      apply (proj1 (F.fit _ _ (proj1 X0))) in E0.
      assert (F0:F.first c d=W.bound c pt) by (unfold F.first,H.len in *;lia).
      rewrite <-F0 in Args. destruct (made _ _ _ _ _ _ O Args) as [O' Args'].
      specialize (App x _ st (c Aux) _ args addr r fn L O' Index Target Args').
      replace (F.first c d+H.len args) with (F.height c d) in App by (now rewrite Height,F0).
      destruct (run x (F.make m c d) (c Aux) (F.first c d) (F.height c d)) as [[[y out] data]|] eqn:Y.
      - destruct App as [st' [v [n [top [L' [O0 [Keep [Z0 [-> [Ty R0]]]]]]]]]].
        eapply supplied;[exact V|exact D0|exact E0|exact F0|exact Y|exact L'|exact O0|exact Keep|exact Z0|exact Ty|exact R0].
      - eapply refusal;[exact L|exact O'|exact P0|exact X0|exact S0|exact D0|exact E0|exact Q0|exact Y|].
        destruct (trap x (F.make m c d) (c Aux) (F.first c d) (F.height c d)).
        + exists [AI_trap]. exact (Callback.traps _ _ _ _ _ _ _ _ _ _ G0 Target (App eq_refl)).
        + exists (C.plug cs (W.invoke pt args addr)). split;[discriminate|].
          apply Reductions.silent. intro f. right. exact (G0 f).
    Qed.
    Theorem service trap root :
      contract trap -> J.service h io I.wrap true p root.
    Proof. intro H0. exact (Driver.service _ _ _ _ _ _ (I.extends _ _ run) (answer _ _ H0)). Qed.
    Theorem pins trap root c x st m args addr :
      Sequential.low_fixed c=true -> Sequential.correctness c ->
      contract trap -> @Initial.ready hf true p st m args addr root ->
      forall q (reset:Processor.inputs),Bits.single (reset RstN)=false ->
      Behavior.refines h io I.wrap true p root
        (GateDialogue.history c (Sequential.tick c q reset)) x st m (Initial.begin_at args addr).
    Proof.
      intros L0 C0 A0 B0. exact (Behavior.gates _ _ _ _ _ _ _ _ _ _ _ _ L0 C0 (service _ _ A0) B0).
    Qed.
  End Semantics.
End External.
