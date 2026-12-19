(* SPDX-License-Identifier: Apache-2.0 *)
(* Restartable invocation. The snapshot after any ordinary return, Wasm
   trap or capacity stop is a coherent input to the next invocation. *)
From Sable Require Export Rearm BoundedPort GateBoot.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module Invocation.
  Local Open Scope N_scope.
  Local Opaque PowerModel.circuit Sequential.stream Sequential.tick.
  Definition cycle {M} (io:Peripheral.port M) m z :=
    exists q (reset:Processor.inputs) ps, Bits.single (reset RstN)=false /\
      Closed.conversation (Protection.limited false io) m Peripheral.Idle
        (GateBoot.pins q reset ps) z.
  Section Program.
    Context {hf:eqtype.Equality.type} (h:host hf).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Local Notation X:=(eqtype.Equality.sort (host_state h)).
    Context {M:Type} (pack:X->Snapshot.store->M) (unpack:M->Snapshot.store).
    Context (imports:bool) (p:program) (r:option value_type) (io:Peripheral.port M).
    Record supports : Prop := {
      attach:forall x m,unpack (pack x m)=m;
      legal:BoundedPort.invariant io (fun s=>BoundedPort.bounded (unpack s));
      service:Journey.service h io pack imports p r
    }.
    Definition result (x:X) (s:store) m args addr (z:Closed.result M)
                      (y:X) (u:store) out last :=
      Closed.state z=pack y out /\
      objects p u out /\ @Procedures.prepared hf imports p u /\ BoundedPort.bounded out /\
      Journey.meaning io imports r (pack x m) PhysicalState.empty
        (Closed.clocks z) (Closed.log z) out (Closed.status z) last /\
      (imports=false -> y=x) /\
      forall f,@reduce_trans hf h (x,s,f,Initial.begin_at args addr) (y,u,f,last).
    Theorem checked x s m args addr z :
      supports -> @Initial.ready hf imports p s m args addr r ->
      cycle io (pack x m) z -> Closed.status z<>10 ->
      exists y u out last,result x s m args addr z y u out last.
    Proof.
      intros [A L G] W [q [reset [ps [Z0 V]]]] N.
      pose proof (Restriction.runnable _ _ _ _ _ _ x _ _ _ _ G W) as K.
      pose proof (GateBoot.filtered io false _ q reset ps _ Z0 K V N) as F.
      pose proof (Behavior.gates _ _ _ _ _ _ _ x _ _ _ _
        Routed.ground PowerInstance.edge G W q reset Z0) as R.
      destruct (Behavior.returns _ _ _ _ _ _ _ _ _ _ _ R ps z F)
        as [y [u [out [last [T [O [Q [B [C P]]]]]]]]].
      exists y,u,out,last. split;[exact T|]. split;[exact O|]. split;[exact Q|].
      split;[|exact (conj B (conj C P))].
      assert (I:BoundedPort.bounded (unpack (pack x m))).
      { rewrite A. exact (BoundedPort.before _ _ _ _ _ _ _ W). }
      pose proof (BoundedPort.complete _ _ _ _ _ _ L I F) as H.
      now rewrite T,A in H.
    Qed.
  End Program.
  Lemma local {hf} (h:host hf) p r :
    supports h (Driver.attach h) id false p r (Driver.local_port p).
  Proof. constructor;[reflexivity|apply BoundedPort.local|apply Driver.local]. Qed.
  Lemma hosted {hf} (h:host hf) p r run trap :
    External.contract h p run trap ->
    supports h Mailbox.wrap snd true p r
      (Mailbox.external (rom p) (mut p) (BoundedPort.monitor run)).
  Proof.
    intro C. constructor;[reflexivity|apply BoundedPort.hosted|].
    exact (External.service h p _ trap r (BoundedPort.transparent _ _ _ _ C)).
  Qed.
  Lemma empty {M} (io:Peripheral.port M) imports m n log t last :
    Journey.meaning io imports None m PhysicalState.empty n log t 0 last -> last=[].
  Proof.
    intros [[_ [[v|] [H [L _]]]]|[[K _]|[[K _]|[K _]]]];try discriminate;try lia.
    exact L.
  Qed.
  Lemma trapped {M} (io:Peripheral.port M) imports r m n log t status last :
    1<=status<=7 ->
    Journey.meaning io imports r m PhysicalState.empty n log t status last -> last=[AI_trap].
  Proof. intros L [[K _]|[[_ X]|[[K _]|[K _]]]];auto;lia. Qed.
  Lemma overflow {M} (io:Peripheral.port M) imports r m n log t last :
    Journey.meaning io imports r m PhysicalState.empty n log t 9 last ->
    exists k u tmp es,(k<n)%nat /\
      Path.moves io m Peripheral.Idle PhysicalState.empty k es tmp Peripheral.Idle u /\ Enter.full u.
  Proof. intros [[K _]|[[K _]|[[_ X]|[K _]]]];try lia. exact X. Qed.
End Invocation.
