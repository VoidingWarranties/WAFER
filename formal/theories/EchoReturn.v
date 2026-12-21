(* SPDX-License-Identifier: Apache-2.0 *)
(* The directly invoked import has the same postcondition as a root
   native function. Even the host event list comes from the execution. *)
From WAFER Require Export EchoRoot.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module EchoReturn.
  Local Open Scope N_scope.
  Local Opaque Clock.next PowerModel.circuit Sequential.stream Sequential.tick.
  Import HostModule EchoChoice EchoReady EchoRoot.
  Local Notation store:=EchoHost.store.
  Local Notation h:=EchoHost.service.
  Definition values a:=MoveTop.vals (reply a).
  Definition returns g a x s m:=
    Invocation.result h Mailbox.wrap true (cpu g a) (Session.result a)
      (EchoGuest.model g) x s m (Session.args a) (addr g a).
  Lemma objects g a (s:store) m c d:World.objects (cpu g a) s m ->
    World.objects (cpu g a) s (output a m c d).
  Proof.
    intro W.
    pose proof (World.objects_scratch _ _ _ _ W
      (World.scratch_write m 3 (c CP) (FrameClock.saved c d) (or_intror eq_refl))) as H.
    pose proof (ReplyState.reply _ _ _ (c Aux) (HostReply.answer (reply a)) H) as T.
    unfold output,HostService.save. destruct (reply a) as [v|];[|exact T].
    exact (World.objects_scratch _ _ _ _ T
      (World.scratch_write _ 2 _ _ (or_introl eq_refl))).
  Qed.
  Theorem semantic g a (s:store) x f:callback g a s ->
    @reduce_trans EchoHost.hf h (x,s,f,Initial.begin_at (Session.args a) (addr g a))
      (Session.args a::x,s,f,Flow.stack (values a)).
  Proof.
    intro K.
    assert (E:Flow.stack (values a)=result_to_stack (result_values (values a))).
    { unfold values. now destruct (reply a). }
    rewrite E. apply Relation_Operators.rt_step.
    exact (@r_invoke_host_success EchoHost.hf h (addr g a) _ tt _ (sigs (Session.result a))
      _ (Session.args a) _ _ s s _ f x (Session.args a::x)
      K eq_refl eq_refl eq_refl (map_length _ _) eq_refl (EchoReply.applies _ _ x s)).
  Qed.
  Theorem meaning g a (s:store) m x (c:Mirror.file) d es:
    invocation g a s m -> callback g a s -> c CP=0 ->
    let out:=output a m c d in
    returns g a x s m (EchoRoot.result a x out es)
      (Session.args a::x) s out (Flow.stack (values a)).
  Proof.
    intros I K C out. split;[reflexivity|].
    split;[exact (objects _ _ _ _ _ _ (heap _ _ _ _ I))|].
    split;[exact (prepared _ _ _ _ I)|]. split.
    - destruct (header _ _ _ _ I) as [k [n [top [_ _ _ B]]]].
      apply (BoundedPort.same m);[now exists n,top|].
      unfold out,output,HostService.save. now destruct (reply a).
    - split;[|split;[discriminate|intro f;exact (semantic _ _ _ _ _ K)]].
      left. split;[reflexivity|]. exists (reply a).
      split;[exact (proj1 (proj2 (EchoReply.returned _ _)))|].
      split;[reflexivity|]. unfold out,output,HostService.save.
      assert (J:FrameClock.first c d=0)
        by (unfold FrameClock.first,FrameClock.height;rewrite C,N.eqb_refl;lia).
      rewrite J. destruct (reply a) as [v|];[|constructor].
      split;[reflexivity|]. split;[apply Snapshot.written|constructor].
  Qed.
  Lemma unique {A} (io:Peripheral.port A) m fuel z w:
    Closed.run io fuel m Peripheral.Idle PhysicalState.empty=Some w ->
    Invocation.cycle io m z -> Closed.status z<>10 -> z=w.
  Proof.
    intros E [q [rst [ps [Z V]]]] N.
    assert (P:Restriction.productive io m Peripheral.Idle PhysicalState.empty)
      by (intro;left;exists fuel,w;exact E).
    pose proof (GateBoot.filtered io false m q rst ps z Z P V N) as G.
    unfold GateBoot.pins,SiliconExecution.pins in G.
    rewrite (GateDialogue.reset _ _ _ _ Routed.ground PowerInstance.edge Z) in G.
    rewrite <-GateDialogue.cold in E. exact (Closed.unique _ _ _ _ _ _ G _ _ E).
  Qed.
  Theorem direct g a (s:store) m x z:ready g -> signature g a -> invocation g a s m -> callback g a s ->
    Invocation.cycle (EchoGuest.model g) (x,m) z -> Closed.status z<>10 ->
    Closed.clocks z=elapsed a /\ Closed.status z=0 /\
    exists out,returns g a x s m z (Session.args a::x) s out (Flow.stack (values a)).
  Proof.
    intros R T I K B N. destruct (completes _ _ _ _ x R T I K) as [c [d [es [C [_ E]]]]].
    rewrite (unique _ _ _ _ _ E B N). split;[reflexivity|]. split;[reflexivity|].
    exists (output a m c d). exact (meaning _ _ _ _ _ _ _ _ I K C).
  Qed.
  Lemma supports g a:Invocation.supports h Mailbox.wrap snd true (cpu g a)
    (Session.result a) (EchoGuest.model g).
  Proof.
    pose proof (Invocation.hosted h (cpu g a) (Session.result a) _ _
       (HostModule.service g (Session.index a) (Session.args a))) as K.
    assert (J:BoundedPort.monitor (handle g)=handle g)
      by exact (EchoContract.identity (cpu g a)).
    unfold EchoGuest.model. rewrite <-J. exact K.
  Qed.
  Theorem checked g a (s:store) m x z:ready g -> signature g a -> invocation g a s m ->
    Invocation.cycle (EchoGuest.model g) (x,m) z -> Closed.status z<>10 ->
    exists y u out last,returns g a x s m z y u out last.
  Proof.
    intros R T I B N. destruct (dispatch _ _ _ _ R T I) as [A|K].
    - exact (Invocation.checked h Mailbox.wrap snd true (cpu g a) (Session.result a) (EchoGuest.model g) x _ _ _ _ z (supports g a) A B N).
    - destruct (direct _ _ _ _ _ _ R T I K B N) as [_ [_ [out W]]].
      eexists _,_,_,_. exact W.
  Qed.
End EchoReturn.
