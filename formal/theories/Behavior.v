(* SPDX-License-Identifier: Apache-2.0 *)
(* A single trace property covers every completed invocation and every
   finite prefix. Termination is not a premise. The continuation at a
   byte boundary tolerates any new choice of finite service delays. *)
From WAFER Require Export Driver Fragments GateDialogue.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine Retire World.
Import WAFER.Display.Display.
Module Behavior.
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
  Module L:=Fragments.
  Local Opaque Closed.history Closed.run Closed.drive Processor.rule_step Sequential.tick.
  Definition trace := list Processor.inputs -> list (Processor.inputs * Peripheral.lanes).
  Section Execution.
    Context {hf:eqtype.Equality.type} (h:host hf).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Local Notation X:=(eqtype.Equality.sort (host_state h)).
    Context {M:Type} (io:Peripheral.port M) (pack:X->Snapshot.store->M)
      (imports:bool) (p:program) (root:option value_type).
    Local Notation covers:=(Reductions.covers h).
    Local Notation ready:=(J.begins h imports p root).
    Local Notation meaning:=(J.meaning io imports root).
    Local Notation result:=(J.result h io pack imports p root).
    Local Notation service:=(J.service h io pack imports p root).
    Definition outcome x st m es z :=
      exists y st' out last,
        Closed.state z=pack y out /\ objects p st' out /\ @D.prepared hf imports p st' /\
        meaning (pack x m) PhysicalState.empty (Closed.clocks z) (Closed.log z) out (Closed.status z) last /\
        (imports=false -> y=x) /\
        forall f,@reduce_trans hf h (x,st,f,es) (y,st',f,last).
    Lemma specification x st m es z :
      result x st m PhysicalState.empty es z -> outcome x st m es z.
    Proof.
      intros [y [st' [out [last [Z0 [O [K [A [B C0]]]]]]]]].
      exists y,st',out,last. exact (conj Z0 (conj O (conj K (conj A
        (conj B (Reductions.sound _ _ _ _ _ _ _ _ C0)))))).
    Qed.
    Definition extension (history:trace) x st m es ps n log tmp t d :=
      exists s k,(0<k)%nat /\
      let more:=fun delays=>history (ps++Closed.drive io k delays tmp t s) in
      (exists z,outcome x st m es z /\ forall delays,
        Closed.conversation io (pack x m) Peripheral.Idle (more delays) z) \/
      (exists y st' out u ys j fs,
        (d<=k)%nat /\ ready y st' out u ys j /\ covers d x st es y st' ys /\
        forall delays,L.prefix io (pack x m) Peripheral.Idle (more delays)
          (n+k) (log++fs) (pack y out) Peripheral.Idle).
    Record refines (history:trace) x st m es : Prop := {
      returns:forall ps z,Closed.conversation io (pack x m) Peripheral.Idle (history ps) z ->
        outcome x st m es z;
      progresses:forall ps n log tmp t,L.prefix io (pack x m) Peripheral.Idle (history ps) n log tmp t ->
        forall d,extension history x st m es ps n log tmp t d
    }.

    Theorem pins history x st m es j b :
      service -> ready x st m PhysicalState.empty es j -> project b=PhysicalState.empty ->
      (forall ps,history ps=Closed.history b ps) -> refines history x st m es.
    Proof.
      intros A B I0 E0. constructor.
      - intros ps z T0. rewrite E0 in T0. apply specification.
        exact (proj2 (J.complete _ _ _ _ _ _ _ _ _ _ _ _ _ A B
          (ex_intro _ b (ex_intro _ ps (conj I0 T0))))).
      - intros ps n log tmp t T0 d. rewrite E0 in T0.
        destruct (J.productive _ _ _ _ _ _ A (S (n+d)) _ _ _ _ _ _ B)
          as [[z [W0 K]]|[y [st' [out [u [ys [r [a [ev [H0 [T1 [V [_ G]]]]]]]]]]]]].
        + rewrite <-I0 in W0. destruct (L.remaining _ _ _ _ _ _ _ _ _ T0 _ _ W0)
            as [_ [k [w [_ [Y Q0]]]]].
          exists (project (L.last b ps)),k. split;[destruct k;[discriminate|lia]|].
          left. exists z. split;[exact (specification _ _ _ _ _ K)|].
          intro ds. rewrite E0,L.cat,Y. eapply L.close;[exact T0|].
          exact (Closed.realizable _ _ _ _ _ _ Q0 ds _ eq_refl).
        + rewrite <-I0 in T1. destruct (L.split _ _ _ _ _ _ _ _ _ T0 a _ _ _ _ ltac:(lia) T1)
            as [_ [k [fs [P0 [Y [_ Q0]]]]]].
          exists (project (L.last b ps)),k. split;[exact P0|]. right.
          exists y,st',out,u,ys,r,fs. split;[lia|]. split;[exact V|]. split.
          * eapply Reductions.weaker;[|exact G]. lia.
          * intro ds. rewrite E0,L.cat. eapply L.append;[exact T0|].
            exact (L.realize _ _ _ _ _ _ _ _ _ Q0 ds _ eq_refl).
    Qed.
    Theorem gates c x st m args addr :
      Sequential.low_fixed c=true -> Sequential.correctness c -> service ->
      @Initial.ready hf imports p st m args addr root ->
      forall q (reset:Processor.inputs),Bits.single (reset RstN)=false ->
      refines (GateDialogue.history c (Sequential.tick c q reset)) x st m (Initial.begin_at args addr).
    Proof.
      intros L0 C0 A B q reset Z0.
      exact (pins _ _ _ _ _ _ _ A (Driver.ready _ _ _ _ _ _ _ _ _ B)
        GateDialogue.cold (fun ps=>GateDialogue.reset _ _ _ ps L0 C0 Z0)).
    Qed.
  End Execution.

  Section ClosedImage.
    Context {hf:eqtype.Equality.type} (h:host hf)
      (hs:eqtype.Equality.sort (host_state h)).
    Local Notation io:=Driver.local_port.
    Definition closed p r hist st m args addr :=
      refines h (io p) (Driver.attach h) false p r hist hs st m (Initial.begin_at args addr).
    Theorem local p r st m args addr c :
      @Initial.ready hf false p st m args addr r ->
      Sequential.low_fixed c=true -> Sequential.correctness c ->
      forall q (reset:Processor.inputs),Bits.single (reset RstN)=false ->
      closed p r (GateDialogue.history c (Sequential.tick c q reset)) st m args addr.
    Proof.
      intros B L0 C0. exact (gates _ _ _ _ _ _ _ _ _ _ _ _ L0 C0 (Driver.local _ _ _) B).
    Qed.
    Theorem call_result p r history st m args addr ps z :
      closed p r history st m args addr ->
      Closed.conversation (io p) m Peripheral.Idle (history ps) z ->
      exists st' last,
        @D.prepared hf false p st' /\ objects p st' (Closed.state z) /\
        R.observed p m PhysicalState.empty (Closed.clocks z)
          (Closed.state z) (Closed.status z) r last /\
        forall f,@reduce_trans hf h (hs,st,f,Initial.begin_at args addr) (hs,st',f,last).
    Proof.
      intros [A B] T0.
      destruct (A _ _ T0) as [y [st' [out [last [Y [O [K [V [U W0]]]]]]]]].
      specialize (U eq_refl). subst y. exists st',last. split;[exact K|].
      unfold Driver.attach in Y,V. rewrite <-Y in O,V. split;[exact O|]. split;[|exact W0].
      destruct V as [G|[G|[[G [i [u [tmp [log [L0 [P0 F0]]]]]]]|[_ [Bad _]]]]];[now left|right;now left| |discriminate].
      right. right. split;[exact G|]. exists i,u,tmp. split;[exact L0|].
      split;[now exists log|exact F0].
    Qed.
  End ClosedImage.
End Behavior.
