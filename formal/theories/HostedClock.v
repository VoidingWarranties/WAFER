(* SPDX-License-Identifier: Apache-2.0 *)
(* The descriptor selects the mailbox with no caller frame.
   The root caller retires through the ordinary return logic after
   the handler supplies both the value and the updated memory bounds. *)
From WAFER Require Export HostedState Burst.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module HostedClock.
  Local Open Scope N_scope.
  Import HostedState.
  Local Opaque Clock.next.
  Local Notation make:=FrameClock.make.
  Local Notation save:=HostService.save.
  Definition elapsed v:=(29+HostService.fuel v+1+1)%nat.
  Lemma cost v:elapsed v=match v with Some _=>130%nat|None=>117%nat end.
  Proof. destruct v;reflexivity. Qed.
  Lemma zero (c:Mirror.file) d:c CP=0 -> FrameClock.first c d=0.
  Proof. intro C. unfold FrameClock.first,FrameClock.height. rewrite C,N.eqb_refl. lia. Qed.
  Lemma base a m (c:Mirror.file) d:descriptor a m d -> c CP=0 ->
    FrameClock.room c d /\
    FrameClock.height c d=FrameClock.first c d+History.len (Session.args a).
  Proof.
    intros [_ [A _]] C. split;[split;[lia|unfold FrameClock.height;now rewrite C,N.eqb_refl]|].
    unfold FrameClock.height. now rewrite C,N.eqb_refl,(zero _ _ C),N.add_0_l.
  Qed.
  Section Port.
    Context {X:Type} (p:program) (run:Mailbox.handler X).
    Local Notation dev:=(Mailbox.external (rom p) (mut p) run).
    Local Notation route:=(Mailbox.route (rom p) (mut p) run).
    Lemma retire x m s k y u t:route x m s k y u t ->
      Machine.ordinary t -> t State=number Fetch -> t CP=0 ->
      exists es,Closed.run dev (k+1+1) (x,m) Peripheral.Idle s=
        Some (Closed.Result (y,u) 0 es (k+1+1)).
    Proof.
      intros [es K] O S C.
      destruct (Unwind.last (rom p) (mut p) u _ O S C) as [v [[fs F] [H G]]].
      pose proof (proj2 (PortExtension.lift _ _ _ _ _ _ _ _ _ _ _
        (Mailbox.extends _ _ run y) F ltac:(unfold PortExtension.live;lia))) as T.
      pose proof (Burst.halt dev v (y,u) H ltac:(rewrite G;reflexivity)) as V.
      rewrite G in V. exists ((es++fs)++[]).
      exact (Path.completes _ _ _ _ _ _ _ _ _ _ _ (Path.compose K T) V).
    Qed.
    Theorem success x m a c d y out v n top:
      Runtime.steps p m PhysicalState.empty 29 m c ->
      Machine.ordinary c -> c State=number Call -> c CP=0 ->
      c Aux=N.of_nat (Session.index a) -> descriptor a m d ->
      StackTypes.types (MoveTop.vals v)=sigs (Session.result a) ->
      run x (make m c d) (c Aux) (FrameClock.first c d) (FrameClock.height c d)=
        Some (y,out,HostReply.answer v) ->
      HostService.keep (make m c d) out -> Launch.bounds out n top ->
      exists es,Closed.run dev (elapsed v) (x,m) Peripheral.Idle PhysicalState.empty=
        Some (Closed.Result (y,save c out d v) 0 es (elapsed v)).
    Proof.
      intros J O S C A D Ty H K B. pose proof (proj1 (base _ _ _ _ D C)) as U.
      destruct D as [P [_ [Ar E]]]. rewrite <-A in P.
      rewrite <-(Leave.arity _ _ Ty) in Ar.
      assert (L:FrameClock.first c d+N.of_nat (length (MoveTop.vals v))<=65535)
        by (rewrite (zero _ _ C);now destruct v).
      destruct (HostService.success (rom p) (mut p) run _ _ _ _ _ _ _ _ _ O S P U E Ar H K B L)
        as [t [Z [W Y _ _ _ V _ _]]].
      pose proof (Mailbox.lift _ _ run x _ _ _ _ _ J ltac:(now rewrite S)) as R.
      exact (retire _ _ _ _ _ _ _ (Mailbox.join _ _ _ _ _ _ _ _ _ _ _ _ _ _ R Z)
        W Y (eq_trans V C)).
    Qed.
    Theorem refusal x m a c d:
      Runtime.steps p m PhysicalState.empty 29 m c ->
      Machine.ordinary c -> c State=number Call -> c CP=0 ->
      c Aux=N.of_nat (Session.index a) -> descriptor a m d ->
      run x (make m c d) (c Aux) (FrameClock.first c d) (FrameClock.height c d)=None ->
      exists es,Closed.run dev 72 (x,m) Peripheral.Idle PhysicalState.empty=
        Some (Closed.Result (x,make m c d) 10 es 72) /\
        In (Peripheral.Failed (Mailbox.command_for (c Aux))) es.
    Proof.
      intros J O S C A D H. pose proof (proj1 (base _ _ _ _ D C)) as U.
      destruct D as [P [_ [_ E]]]. rewrite <-A in P.
      exact (ReplyPath.refused p run _ _ _ _ _ _ J O S P U E H).
    Qed.
  End Port.
End HostedClock.
