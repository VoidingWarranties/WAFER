(* SPDX-License-Identifier: Apache-2.0 *)
(* Start from a reset physical state on the pinned design. The restricted
   port can refuse requests. Neither a device fault nor a changed single
   journal word can authorize guest execution. *)
From WAFER Require Export Publication Protection SiliconSource.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module GateBoot.
  Local Open Scope N_scope.
  Local Opaque BootSource.rom BootLaunch.machine BootLaunch.loaded BootSource.store
    PowerModel.circuit Sequential.stream Sequential.tick.
  Local Notation final:=(Closed.result Snapshot.store).
  Definition pins:=SiliconExecution.pins.
  Definition port p:=Protection.device (rom p) (mut p).
  Definition run b xs n ys (z:final) :=
    let p:=BootLaunch.machine b xs n ys in
    exists q (reset:Processor.inputs) ps,Bits.single (reset RstN)=false /\
      Closed.conversation (port p) (image p) Peripheral.Idle (pins q reset ps) z.
  Definition saved b xs n ys z :=
    let m:=Closed.state z in
    (forall j v,nth_error xs j=Some v ->
      Snapshot.data m 4 (BootMemory.low+N.of_nat j)=v) /\
    (forall j v,nth_error ys j=Some v ->
      Snapshot.data m 4 (BootMemory.mid+N.of_nat j)=v) /\
    Protection.frame (image (BootLaunch.machine b xs n ys)) m.
  Theorem inputs b xs n ys z :
    BootMemory.blob xs -> BootMemory.blob ys -> BootLaunch.launched b xs n ys ->
    run b xs n ys z -> saved b xs n ys z.
  Proof.
    intros [X _] [Y _] [_ A B _] [q [reset [ps [Z0 V]]]].
    pose proof (Protection.complete _ _ _ _ _ _ V) as G.
    split; [|split;[|exact G]];
      eapply Protection.snapshot;try exact G;try exact A;try exact B;
      unfold BootMemory.low,BootMemory.mid,BootMemory.limit,Declarations.len,
        Protection.low,Protection.limit in *;lia.
  Qed.
  Theorem filtered {M} (io:Peripheral.port M) boot m q (reset:Processor.inputs) ps z :
    Bits.single (reset RstN)=false ->
    Restriction.productive io m Peripheral.Idle PhysicalState.empty ->
    Closed.conversation (Protection.limited boot io) m Peripheral.Idle (pins q reset ps) z ->
    Closed.status z<>10 ->
    Closed.conversation io m Peripheral.Idle (pins q reset ps) z.
  Proof.
    intros Z0 Y H N. unfold pins,SiliconExecution.pins in *.
    rewrite (GateDialogue.reset _ _ _ _ Routed.ground PowerInstance.edge Z0) in *.
    rewrite <-GateDialogue.cold in Y.
    exact (Restriction.replay _ _ (Protection.extension boot io) ps Sequential.cleared _ _ _ Y N H).
  Qed.
  Theorem valid b xs n ys z :
    BootLaunch.launched b xs n ys -> run b xs n ys z -> Closed.status z<>10 ->
    Publication.observed b xs n ys z.
  Proof.
    intros K [q [reset [ps [Z0 V]]]] N.
    pose proof (BootLaunch.ready _ _ _ _ K) as R.
    pose proof (Restriction.local ClosedSource.E.host_instance tt _ _ _ _ _ _ R) as A.
    pose proof (proj2 (SiliconExecution.local ClosedSource.E.host_instance tt _ _ _ _ _ _ R)
      q reset Z0) as B.
    eapply Publication.observation;[exact B|].
    exact (filtered _ true _ q reset ps _ Z0 A V N).
  Qed.
  Theorem accepted xs n ys z p : Publication.verdict xs n ys z=Some p ->
    Closed.status z=0 \/ Closed.status z=1.
  Proof.
    intro V. apply CaptureLog.exact in V as [e [_ H]].
    apply Receipt.certifies in H as [_ X]. destruct p;[right|left];exact (proj1 X).
  Qed.
  Theorem boot xs n ys :
    BootMemory.blob xs -> n<2^32 -> BootMemory.blob ys ->
    SiliconExecution.physical /\
    exists b es,BootSource.checked b es /\ BootLaunch.launched b xs n ys /\
      forall z,run b xs n ys z -> saved b xs n ys z /\
      (Publication.observed b xs n ys z \/
       (Closed.status z=10 /\ Publication.verdict xs n ys z=None)).
  Proof.
    intros X N Y. split;[exact SiliconExecution.checked|].
    destruct (BootLaunch.arbitrary _ _ _ X N Y) as [b [es [Q K]]].
    exists b,es. split;[exact Q|]. split;[exact K|]. intros z V.
    split;[exact (inputs _ _ _ _ _ X Y K V)|].
    destruct (N.eq_dec (Closed.status z) 10) as [T|T].
    - right. split;[exact T|]. destruct (Publication.verdict xs n ys z) eqn:D;[|reflexivity].
      apply accepted in D. lia.
    - left. exact (valid _ _ _ _ _ K V T).
  Qed.
  Section Admission.
    Context {hf:eqtype.Equality.type} (h:host hf) (x:eqtype.Equality.sort (host_state h)).
    Variable s:store_record (eqtype.Equality.sort hf).
    Variable d:Catalog.directory.
    Variable e:Claims.env.
    Variable xs:list N.
    Variable n:N.
    Variable ys:list N.
    Hypothesis wire:CatalogBytes.decode n ys=Some e.
    Hypothesis sync:Claims.synced s d e.
    Variable loader:Binary.file.
    Variable z:final.
    Hypothesis booted:BootLaunch.launched loader xs n ys.
    Hypothesis transfer:run loader xs n ys z.
    Local Notation receipt:=(Publication.verdict xs n ys z).
    Local Notation changed:=(Publication.commit s d xs n ys z).
    Theorem denied r : receipt=Some (Compact.Rejected r) ->
      SiliconExecution.physical /\ Publication.completed loader xs n ys z [AI_trap] /\
      Install.rejected h s d Receipt.cap xs r /\
      CaptureLog.word (Closed.state z) CaptureLog.fields=Receipt.code r /\ changed=s.
    Proof.
      intro V. split;[exact SiliconExecution.checked|].
      pose proof (accepted _ _ _ _ _ V) as T.
      exact (Publication.rejected h x _ _ _ _ _ _ wire sync _ _ _
        (valid _ _ _ _ _ booted transfer ltac:(lia)) V).
    Qed.
    Theorem grant : CaptureLog.outcome receipt=1 ->
      SiliconExecution.physical /\ exists b is es us vs,
        receipt=Some (Compact.Prepared b is es us) /\
        Publication.issued h s d e xs n ys b z is es us vs /\
        (exists i,Publication.completed loader xs n ys z (Flow.stack [VAL_int32 i]) /\
          Linear.raw (VAL_int32 i)=Declarations.len (Journal.rows b us)) /\
        forall imports key j args r,
          Deploy.fits imports s xs b is vs ->
          Exports.first (Binary.ast b) es key j args r -> Deploy.native is j ->
          let p:=Deploy.installed s xs b is vs changed j args in
          let addr:=Deploy.target s b vs j in
          let m:=Binary.ast b in let i:=Allocation.fresh s m vs in
          SiliconSource.origin h s d xs b is es vs changed i
            (map (Allocation.export i) (mod_exports m)) (Instantiate.start m i) key addr /\
          @Initial.ready hf imports p changed (image p) args addr r.
    Proof.
      intros H. apply CaptureLog.ready in H as [b [is [es [us V]]]].
      pose proof (accepted _ _ _ _ _ V) as T.
      destruct (Publication.prepared h x _ _ _ _ _ _ wire sync _ _ _ _ _ _
        (valid _ _ _ _ _ booted transfer ltac:(lia)) V) as [Y [_ [_ [vs D]]]].
      split;[exact SiliconExecution.checked|]. exists b,is,es,us,vs.
      split;[exact V|]. split;[exact D|]. split;[exact Y|].
      intros imports key j args r F G N p addr m i. destruct D as [_ [E [_ W]]].
      unfold p. rewrite W. unfold Instantiate.built in E.
      exact (SiliconSource.package h x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E F G N).
    Qed.
  End Admission.
End GateBoot.
