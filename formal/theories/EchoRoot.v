(* SPDX-License-Identifier: Apache-2.0 *)
(* A root callback uses the ordinary descriptor path at control
   depth zero. Prove a finite route through reset, host writes and
   reads, stack restoration and retirement. *)
From Sable Require Export EchoReady Burst.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module EchoRoot.
  Local Open Scope N_scope.
  Local Opaque Clock.next.
  Import HostModule EchoChoice EchoReady.
  Local Notation idx a:=(N.of_nat (Session.index a)).
  Local Notation store:=EchoHost.store.
  Definition reply a:=EchoReply.result (Session.args a) (Session.result a).
  Definition elapsed a:=(29+HostService.fuel (reply a)+1+1)%nat.
  Definition spec a m d:=
    FrameClock.provided m (idx a) d /\
    FrameClock.args d=History.len (Session.args a) /\
    FrameClock.result d=MoveTop.has (reply a) /\ FrameClock.entry d=0.
  Theorem descriptor g a (s:store) m:ready g -> signature g a ->
    invocation g a s m -> callback g a s -> exists d,spec a m d.
  Proof.
    intros R T I K.
    destruct (Procedures.lookup _ _ _ (prepared _ _ _ _ I) _ _
        (map typeof (Session.args a)) (Session.result a) _ (small _ _ R T)
        (addressed _ _ R T) K eq_refl) as [ts es d x z J _|fn d _ J [A B] F S E _];
        [unfold callback in K;congruence|].
    exists d. split.
    - split;[exact A|]. rewrite (World.layout _ _ _ (heap _ _ _ _ I)) by (right;lia). exact B.
    - split;[unfold History.len in *;now rewrite F,map_length|].
      split;[|exact E]. rewrite S. unfold reply,EchoReply.result. now destruct (Session.result a).
  Qed.
  Definition output a m c d:=
    HostService.save c (FrameClock.make m c d) d (reply a).
  Theorem enter g a (s:store) m (x:EchoRam.log) c d n top:
    ready g -> signature g a -> invocation g a s m -> callback g a s ->
    spec a m d -> Machine.ordinary c -> c State=number Call -> c Aux=idx a ->
    c CP=0 -> Launch.bounds m n top ->
    exists t,Mailbox.route (code g) (EchoGuest.mutable g) (handle g)
        x m c (HostService.fuel (reply a)) (Session.args a::x) (output a m c d) t /\
      HostService.resumed c d n top (reply a) t.
  Proof.
    intros R T I K [P [A [V E]]] O S L C B.
    assert (F:FrameClock.first c d=0).
    { unfold FrameClock.first,FrameClock.height. rewrite C,N.eqb_refl. lia. }
    assert (H:FrameClock.height c d=FrameClock.first c d+History.len (Session.args a)).
    { unfold FrameClock.height. now rewrite C,N.eqb_refl,F,N.add_0_l. }
    assert (Y:Launch.bounds (FrameClock.make m c d) n top) by exact B.
    assert (J:FrameClock.room c d).
    { split;[lia|]. unfold FrameClock.height. now rewrite C,N.eqb_refl. }
    assert (D:NativeCall.arguments (FrameClock.make m c d) (FrameClock.first c d) (Session.args a)).
    { apply (proj2 (External.made _ _ _ _ _ _ (heap _ _ _ _ I)
        ltac:(rewrite F;exact (arguments _ _ _ _ I)))). }
    apply HostService.success;try assumption.
    - rewrite L. exact P.
    - rewrite L,H. exact (total _ _ _ _ _ _ _ _ _ _ _ _ _ _ R (prepared _ _ _ _ I)
        (addressed _ _ R T) K D Y).
    - intros j k _. reflexivity.
    - rewrite F. now destruct (reply a).
  Qed.
  Theorem retire g x m s k y u t:
    Mailbox.route (code g) (EchoGuest.mutable g) (handle g) x m s k y u t ->
    Machine.ordinary t -> t State=number Fetch -> t CP=0 ->
    exists es,Closed.run (EchoGuest.model g) (k+1+1) (x,m) Peripheral.Idle s=
      Some (Closed.Result (y,u) 0 es (k+1+1)).
  Proof.
    intros [es K] O S C.
    destruct (Unwind.last (code g) (EchoGuest.mutable g) u _ O S C) as [v [[fs F] [H G]]].
    pose proof (proj2 (PortExtension.lift _ _ _ _ _ _ _ _ _ _ _
      (Mailbox.extends _ _ (handle g) y) F ltac:(unfold PortExtension.live;lia))) as T.
    pose proof (Burst.halt (EchoGuest.model g) v (y,u) H ltac:(rewrite G;reflexivity)) as V.
    rewrite G in V. exists ((es++fs)++[]).
    exact (Path.completes _ _ _ _ _ _ _ _ _ _ _ (Path.compose K T) V).
  Qed.
  Definition result a (x:EchoRam.log) (u:Snapshot.store) es:=
    Closed.Result (Session.args a::x,u) 0 es (elapsed a).
  Theorem completes g a (s:store) m x:ready g -> signature g a ->
    invocation g a s m -> callback g a s ->
    exists (c:Mirror.file) d es,c CP=0 /\ spec a m d /\
      Closed.run (EchoGuest.model g) (elapsed a) (x,m) Peripheral.Idle PhysicalState.empty=
        Some (result a x (output a m c d) es).
  Proof.
    intros R T I K. destruct (descriptor _ _ _ _ R T I K) as [d G].
    destruct (header _ _ _ _ I) as [k [n [top V]]].
    destruct (Launch.entry (code g) (EchoGuest.mutable g) _ _ _ _ _ V)
      as [c [J [O [S [A [[C _] _]]]]]].
    destruct (enter g a s m x c d n top R T I K G O S A C (Launch.limit _ _ _ _ _ V))
      as [t [P [W Y _ _ _ U _ _]]].
    pose proof (Mailbox.lift _ _ (handle g) x _ _ _ _ _ J ltac:(rewrite S;discriminate)) as D.
    destruct (retire g _ _ _ _ _ _ _ (Mailbox.join _ _ _ _ _ _ _ _ _ _ _ _ _ _ D P)
      W Y (eq_trans U C)) as [es E].
    exists c,d,es. exact (conj C (conj G E)).
  Qed.
  Theorem cost a:elapsed a=match Session.result a with None=>117%nat|Some _=>130%nat end.
  Proof. unfold elapsed,reply,EchoReply.result. now destruct (Session.result a). Qed.
End EchoRoot.
