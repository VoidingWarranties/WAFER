(* SPDX-License-Identifier: Apache-2.0 *)
(* A well-typed guest cannot manufacture a storage fault. Induct on
   the remaining acknowledged edges. At a callback use totality of
   this particular host and preservation of the page bounds. *)
From Sable Require Export GuestImage EchoRoot.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Import Processor Mirror.
Module GuestService.
  Local Open Scope N_scope.
  Import HostModule EchoChoice.
  Local Opaque PhysicalState.tick PhysicalState.observe Closed.run Clock.next
    Snapshot.get EchoGuest.model HostModule.handle.
  Module R:=Runtime.
  Module F:=FrameClock.
  Module I:=Mailbox.
  Module T:=MoveTop.
  Module A:=HostService.
  Module W:=Within.
  Local Notation h:=EchoHost.service.
  Local Notation result:=(Closed.result EchoRam.model).
  Section Native.
    Context (g:guest) (a:Session.request).
    Hypothesis G:HostModule.ready g.
    Local Notation p:=(cpu g a).
    Local Notation root:=(Session.result a).
    Local Notation dev:=(I.external (rom p) (mut p) (handle g)).
    Local Notation seen x m s z:=(Frontier.observed dev (I.wrap x m) Peripheral.Idle s z).
    Definition pending (z:result):=exists x st m s es k,
      GuestAccess.intact m /\ Journey.begins h true p root x st m s es k /\ seen x m s z.
    Definition shorter (z:result):=Closed.status z<>10 \/
      exists w,pending w /\ (Closed.clocks w<Closed.clocks z)%nat /\ Closed.status z=Closed.status w.
    Local Transparent EchoGuest.model.
    Lemma kept m l s n es u r t:Path.moves dev m l s n es u r t ->
      GuestImage.valid m -> GuestImage.valid u.
    Proof.
      intro E. induction E;intro V;[assumption| |auto].
      exact (BoundedPort.preserves _ _ _ _ _ _ _ _ _ _
        (GuestAccess.stable _ _ (GuestImage.discipline g G)) V H0).
    Qed.
    Lemma hop x m s z n log y u st t pt cs:
      (0<n)%nat -> Path.moves dev (I.wrap x m) Peripheral.Idle s n log (I.wrap y u) Peripheral.Idle t ->
      @R.invariant EchoHost.hf true p root st u t pt cs ->
      GuestAccess.intact m -> seen x m s z -> shorter z.
    Proof.
      intros N E V B C. destruct (Frontier.strip _ _ _ _ _ _ _ _ _ E _ C) as [w [P ->]].
      right. exists w. split;[|split;[change (Closed.clocks w<n+Closed.clocks w)%nat;lia|reflexivity]].
      exists y,st,u,t,(R.view pt cs),(Focus.rank pt).
      exact (conj (kept _ _ _ _ _ _ _ _ E B) (conj (Driver.begin_exec h _ _ _ _ _ _ _ _ _ V) P)).
    Qed.
    Lemma stop x m s z n out c:Runtime.stopped p m s n out c ->
      c<>10 -> seen x m s z -> shorter z.
    Proof.
      intros [log K] N C. left.
      pose proof (Transport.terminal _ _ _ _ _ _ _ _ (I.extends _ _ (handle g) x) K N) as E.
      rewrite (Frontier.decided _ _ _ _ _ C _ _ E). exact N.
    Qed.
    Lemma reply x st m s es j c pt cs args addr r d fn z:
      @Procedures.prepared EchoHost.hf true p st -> World.objects p st m ->
      R.service h x p root st m s es j c pt cs args addr r d fn ->
      GuestAccess.intact m -> seen x m s z -> shorter z.
    Proof.
      intros L O V B C.
      destruct V as [V0 [Index _] Target Desc Count Ar Q0 _ Ag Root _].
      pose proof V0 as [[P0 X0 S0 _ _ _ _ _] _].
      pose proof (Procedures.provided _ _ _ _ (layout _ _ _ O) Desc) as D0.
      destruct (Enter.request _ _ _ _ _ _ _ _ d V0) as [Height Args].
      unfold History.len in Count. rewrite map_length in Count.
      assert (Size:F.args d<=F.height c d) by (unfold History.len in *;lia).
      destruct (F.full c d) eqn:E.
      { pose proof (F.call_frame (rom p) (mut p) _ _ _ X0 S0 D0) as J. rewrite E in J.
        pose proof (Unwind.reported _ _ _ _ _ _ J ltac:(lia)) as K.
        exact (stop _ _ _ _ _ _ _ (R.extend _ _ _ _ _ _ _ _ _ P0 K) ltac:(discriminate) C). }
      apply (proj1 (F.fit _ _ (proj1 X0))) in E.
      assert (K:F.first c d=W.bound c pt) by (unfold F.first,History.len in *;lia).
      rewrite <-K in Args. destruct (External.made _ _ _ _ _ _ O Args) as [O' Y].
      assert (Z:BoundedPort.bounded (F.make m c d)).
      { eapply BoundedPort.same;[exact (proj2 B)|]. apply Snapshot.distinct. lia. }
      destruct Z as [n [top Z]].
      pose proof (HostModule.total g (Session.index a) (Session.args a) st x _ _ _ args _ r _ _ _
        G L Index Target Y Z) as Reply.
      replace (F.first c d+N.of_nat (length args)) with (F.height c d) in Reply
        by (unfold History.len in *;lia).
      set (v:=EchoReply.result args r) in *.
      pose proof (proj1 (proj2 (EchoReply.returned args r))) as Ty.
      assert (Keep:A.keep (F.make m c d) (F.make m c d)) by (intros i k H;reflexivity).
      rewrite <-(Leave.arity _ _ Ty) in Ar.
      destruct (N.le_gt_cases (F.first c d+N.of_nat (length (T.vals v))) 65535) as [U|U].
      - destruct (A.success (rom p) (mut p) (handle g) _ _ _ _ _ _ _ _ _
          X0 S0 D0 E Q0 Ar Reply Keep Z U) as [t [T1 W1]].
        pose proof (ReplyState.resumed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          V0 Ag Root K L O' W1 Z Keep Ty) as Inv.
        pose proof (I.lift _ _ (handle g) x _ _ _ _ _ P0 ltac:(now rewrite S0)) as T0.
        destruct (I.join _ _ _ _ _ _ _ _ _ _ _ _ _ _ T0 T1) as [log T2].
        eapply hop;[|exact T2|exact Inv|exact B|exact C]. unfold A.fuel. lia.
      - destruct (ReplyPath.exhausted _ (handle g) _ _ _ _ _ _ _ _ _ _ _ P0 X0 S0 D0 E Q0 Ar Reply Keep Z U)
          as [[log T1] _].
        left. rewrite (Frontier.decided _ _ _ _ _ C _ _ T1). discriminate.
    Qed.
    Lemma progress z:pending z -> shorter z.
    Proof.
      intros [x [st [m [s [es [k [B [[L [O D]] C]]]]]]]].
      destruct D as [st' out t pt cs n N [log P0] V _|
        n out status last E _ Y _|n c pt cs args addr r d fn _ _ E].
      - destruct (R.running _ _ _ _ _ _ _ _ V) as [_ [_ [_ B0]]].
        pose proof (Prefix.state _ _ _ (Retire.position _ _ _ _ _ _ B0)) as U.
        pose proof (proj2 (PortExtension.lift _ _ _ _ _ _ _ _ _ _ _
          (I.extends _ _ (handle g) x) P0 ltac:(unfold PortExtension.live;now rewrite U))) as T1.
        exact (hop _ _ _ _ _ _ _ _ _ _ _ _ N T1 V B C).
      - eapply stop;[exact E| |exact C]. destruct Y as [[J _]|[[J _]|[J _]]];lia.
      - exact (reply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L O E B C).
    Qed.
    Theorem finite z:pending z -> Closed.status z<>10.
    Proof.
      enough (H:forall k w,(Closed.clocks w<k)%nat -> pending w -> Closed.status w<>10)
        by (apply (H (S (Closed.clocks z)) z);lia).
      induction k as [|k IH];intros w L P;[lia|].
      destruct (progress _ P) as [X|[u [Q [K E]]]];[exact X|].
      rewrite E. exact (IH u ltac:(lia) Q).
    Qed.
    Theorem checked x st m z:signature g a -> EchoReady.invocation g a st m ->
      GuestAccess.intact m -> Invocation.cycle (EchoGuest.model g) (x,m) z ->
      GuestAccess.intact (snd (Closed.state z)) /\ Closed.status z<>10.
    Proof.
      intros T V B E. destruct (GuestImage.complete g (x,m) z G B E) as [K [ps X]].
      split;[exact K|].
      assert (C:seen x m PhysicalState.empty z).
      { exists Sequential.cleared,ps. exact (conj GateDialogue.cold X). }
      destruct (EchoReady.dispatch _ _ _ _ G T V) as [A0|H].
      - apply finite. eexists _,_,_,_,_,_. exact (conj B (conj (Driver.ready h _ _ _ x _ _ _ _ A0) C)).
      - destruct (EchoRoot.completes _ _ _ _ x G T V H) as [c [d [log [_ [_ J]]]]].
        rewrite (Frontier.decided _ _ _ _ _ C _ _ J). discriminate.
    Qed.
  End Native.
End GuestService.
