(* SPDX-License-Identifier: Apache-2.0 *)
(* A complete root mailbox invocation. The handler determines
   whether a refusal is a host trap or a transport fault. Preserve
   the actual store and return bits, even after a change in heap size. *)
From Sable Require Export HostedGuard HostedClock.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module HostedReturn.
  Local Open Scope N_scope.
  Import HostedEntry HostedState HostedGuard.
  Local Opaque Clock.next.
  Local Notation make:=FrameClock.make.
  Local Notation save:=HostService.save.
  Local Notation vals:=MoveTop.vals.
  Section Client.
    Context {hf:eqtype.Equality.type} (g:@guest hf) (h:host hf).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Local Notation X:=(eqtype.Equality.sort (host_state h)).
    Context (run:Mailbox.handler X).
    Local Notation io:=(device g h run).
    Local Notation port:=(BoundedPort.monitor run).
    Definition outcome a x s m:=Behavior.outcome h io Mailbox.wrap true (cpu g a)
      (Session.result a) x s m (Initial.begin_at (Session.args a) (addr g a)).
    Definition used (a:Session.request) (z:Closed.result (X*Snapshot.store)):=
      (Closed.status z=0 /\ Closed.clocks z=
        match Session.result a with None=>117%nat|Some _=>130%nat end) \/
      (Closed.status z=10 /\ Closed.clocks z=72%nat).
    Lemma invokes a (s:store) fn x y u r:callback g a s fn ->
      @host_application hf h x s (Callback.signature (Session.args a) (Session.result a))
        fn (Session.args a) y (Some (u,r)) -> forall f,
      @reduce_trans hf h (x,s,f,Initial.begin_at (Session.args a) (addr g a))
        (y,u,f,result_to_stack r).
    Proof.
      intros K A f. apply Relation_Operators.rt_step.
      exact (@r_invoke_host_success hf h (addr g a) _ fn _ (sigs (Session.result a))
        _ (Session.args a) _ _ s u _ f x y K eq_refl eq_refl eq_refl (map_length _ _) eq_refl A).
    Qed.
    Lemma saved a (u:store) out (c:Mirror.file) d v:objects (cpu g a) u out ->
      objects (cpu g a) u (save c out d v).
    Proof.
      intro O. pose proof (ReplyState.reply _ _ _ (c Aux) (HostReply.answer v) O) as R.
      unfold HostService.save. destruct v;[|exact R].
      exact (World.objects_scratch _ _ _ _ R (World.scratch_write _ 2 _ _ (or_introl eq_refl))).
    Qed.
    Lemma success a x s m fn (c:Mirror.file) d y out u v es:
      callback g a s fn -> c CP=0 ->
      @Procedures.prepared hf true (cpu g a) u -> objects (cpu g a) u out ->
      StackTypes.types (vals v)=sigs (Session.result a) ->
      @host_application hf h x s (Callback.signature (Session.args a) (Session.result a)) fn
        (Session.args a) y (Some (u,result_values (vals v))) ->
      let z:=Closed.Result (y,save c out d v) 0 es (HostedClock.elapsed v) in
        outcome a x s m z /\ used a z.
    Proof.
      intros K C P O Y A z. split.
      - exists y,u,(save c out d v),(Flow.stack (vals v)).
        split;[reflexivity|]. split;[exact (saved _ _ _ _ _ _ O)|]. split;[exact P|].
        split;[|split;[discriminate|]].
        + left. split;[reflexivity|]. exists v. split;[exact Y|]. split;[reflexivity|].
          unfold HostService.save. rewrite (HostedClock.zero _ _ C). destruct v;[|constructor].
          split;[reflexivity|]. split;[apply Snapshot.written|constructor].
        + assert (E:Flow.stack (vals v)=result_to_stack (result_values (vals v))) by now destruct v.
          rewrite E. exact (invokes _ _ _ _ _ _ _ K A).
      - left. split;[reflexivity|].
        cbn [z Closed.clocks]. rewrite HostedClock.cost.
        pose proof (Leave.arity _ _ Y). now destruct v,(Session.result a).
    Qed.
    Lemma refusal a x s m fn (c:Mirror.file) d es (report:bool):
      callback g a s fn -> @Procedures.prepared hf true (cpu g a) s ->
      objects (cpu g a) s (make m c d) ->
      In (Peripheral.Failed (Mailbox.command_for (c Aux))) es ->
      (report=true -> @host_application hf h x s (Callback.signature (Session.args a) (Session.result a))
        fn (Session.args a) x (Some (s,result_trap))) ->
      let z:=Closed.Result (x,make m c d) 10 es 72 in outcome a x s m z /\ used a z.
    Proof.
      intros K P O J A z. split;[|right;now split].
      exists x,s,(make m c d),(if report then [AI_trap] else Initial.begin_at (Session.args a) (addr g a)).
      split;[reflexivity|]. split;[exact O|]. split;[exact P|]. split.
      - right. right. right. split;[reflexivity|]. split;[reflexivity|].
        exists (Mailbox.command_for (c Aux)). now split.
      - split;[discriminate|]. destruct report.
        + exact (invokes _ _ _ _ _ _ _ K (A eq_refl)).
        + intro f. apply Relation_Operators.rt_refl.
    Qed.
  End Client.
End HostedReturn.
