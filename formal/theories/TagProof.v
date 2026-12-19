(* SPDX-License-Identifier: Apache-2.0 *)
(* Relate the executable transactions and the mathematical port in both
   directions. Count active clocks directly on the same pin history. *)
From Sable Require Export TagCount.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Import Bench.
Module TagProof.
  Local Open Scope N_scope.
  Local Opaque GuardRun.latch GuardRun.output GuardStore.probe GuardStore.send
    GuardEvents.trace GateDialogue.history GuardLink.connected PowerModel.circuit Sequential.tick.
  Import Tagged.
  Section Link.
    Context {A B} (P:A->B->Prop) io model (wrap:A->Runner.state) k
      (H:implements io wrap k) (D:RamPort.refines P io model).
    Definition advance q ps u:=State (fold_left tick ps (chip q)) u.
    Theorem decode m s q ds ps u t c:P m s ->
      trace k q (wrap m) ds ps u t (Some c) ->
      exists z,play model s q ds z (advance q ps u) /\ Closed.status z=c /\
        TagCount.clocks k q (wrap m) ds ps=N.of_nat (Closed.clocks z) /\
        exists out,P out (Closed.state z) /\ t=wrap out.
    Proof.
      intros K T. apply (record _ _ _ H) in T as [L [out [X W]]].
      destruct (RamLink.forward _ _ _ D _ _ _ _ _ _ _ X _ K) as [v [J R]].
      destruct (RamTurns.trace _ _ _ _ _ _ _ _ J) as [z [G [V U]]]. subst v.
      exists z. split.
      - exists ps. cbn [advance board chip]. now rewrite V.
      - split;[exact V|]. split.
        + exact (f_equal N.of_nat (TagCount.elapsed _ _ _ _ _ H D m s _ _ _ _ K L G)).
        + exists out. exact (conj R W).
    Qed.
    Theorem encode m s q ds z v:P m s -> Forall StationWire.normal ds ->
      play model s q ds z v ->
      exists ps out,trace k q (wrap m) ds ps (board v) (wrap out) (Some (Closed.status z)) /\
        P out (Closed.state z) /\ advance q ps (board v)=v /\
        TagCount.clocks k q (wrap m) ds ps=N.of_nat (Closed.clocks z).
    Proof.
      intros K L [ps [J [G R]]].
      destruct (RamLink.reverse _ _ _ D _ _ _ _ _ _ _ J _ K) as [out [X U]].
      exists ps,out. split.
      - apply (record _ _ _ H). split;[exact L|]. now exists out.
      - split;[exact U|]. split.
        + unfold advance. rewrite <-R. now destruct v.
        + exact (f_equal N.of_nat (TagCount.elapsed _ _ _ _ _ H D m s _ _ _ _ K L G)).
    Qed.
  End Link.
End TagProof.
