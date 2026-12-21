(* SPDX-License-Identifier: Apache-2.0 *)
(* No assumption of a boot result or of a returned guest value. Each
   theorem quantifies over initial hardware state and service delays. *)
From WAFER Require Import BenchDemo BootAddition BootMalformed BootValidation BootLinkage BootSegments BootEncoding BootStart BootTrap PayloadCheck PayloadMemory.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Import BenchDemo BootCases.
Module BootPaths.
  Local Open Scope N_scope.
  Definition add:=Session.Request (Some WasmPilot.name) O [] (Some T_i32).
  Definition start:=Session.Request None O [] None.
  Definition invoke:=Session.Request (Some [Byte.x78]) O [] None.
  Definition answer:=response SampleImage.bytes None add.
  Lemma add_ready:sequence SampleImage.bytes true None [(add,answer)].
  Proof.
    apply BenchCalls.step.
    - split;[apply Nat.le_0_l|]. split;[reflexivity|]. exists O. vm_compute. now split.
    - apply recompute. vm_compute. reflexivity.
    - contradiction.
    - constructor. discriminate.
  Qed.
  Theorem addition:
    complete SampleImage.bytes 470822 [(add,answer)] O true /\
    Closed.clocks answer=286%nat /\ Closed.status answer=0 /\
    Closed.log answer=FullAdd.events /\ Snapshot.get (Closed.state answer) 2 0=Some 42.
  Proof.
    split.
    - assert (V:usable SampleImage.bytes) by (vm_compute;now repeat split).
      pose proof (end_to_end _ _ _ V BootAddition.add add_ready) as H.
      assert (N:Binary.start (BenchDemo.file SampleImage.bytes)=None) by (vm_compute;reflexivity).
      unfold Session.released in H. now rewrite N in H.
    - vm_compute. now repeat split.
  Qed.
  Definition init_result:=response normal None start.
  Definition first_result:=response normal (Some (Closed.state init_result)) invoke.
  Definition second_result:=response normal (Some (Closed.state first_result)) invoke.
  Definition chain:=[(start,init_result);(invoke,first_result);(invoke,second_result)].
  Lemma normal_ready:sequence normal true None chain.
  Proof.
    apply BenchCalls.step.
    - split;[apply Nat.le_0_l|]. vm_compute. now repeat split.
    - apply recompute. vm_compute. reflexivity.
    - intro. split;vm_compute;[discriminate|auto].
    - apply BenchCalls.step.
      + split;[apply Nat.le_0_l|]. exists O. vm_compute. now split.
      + apply recompute. vm_compute. reflexivity.
      + intro. split;vm_compute;[discriminate|auto].
      + apply BenchCalls.step.
        * split;[apply Nat.le_0_l|]. exists O. vm_compute. now split.
        * apply recompute. vm_compute. reflexivity.
        * contradiction.
        * constructor. discriminate.
  Qed.
  Theorem after_start:
    complete normal 399966 chain 1%nat true /\
    map (fun t=>N.of_nat (Closed.clocks (snd t))) chain=[91;91;91] /\
    map (fun t=>Closed.status (snd t)) chain=[0;0;0].
  Proof.
    split.
    - assert (V:usable normal) by (vm_compute;now repeat split).
      pose proof (end_to_end _ _ _ V BootStart.committing normal_ready) as H.
      assert (S0:Binary.start (BenchDemo.file normal)=Some (Exports.starts O)) by (vm_compute;reflexivity).
      assert (R:Session.released (BenchDemo.file normal) chain=true) by (vm_compute;reflexivity).
      now rewrite S0,R in H.
    - vm_compute. now split.
  Qed.
  Definition fault:=response trap None start.
  Lemma trap_ready:sequence trap true None [(start,fault)].
  Proof.
    apply BenchCalls.step.
    - split;[apply Nat.le_0_l|]. vm_compute. now repeat split.
    - apply recompute. vm_compute. reflexivity.
    - contradiction.
    - constructor. discriminate.
  Qed.
  Theorem no_exports:
    complete trap 420321 [(start,fault)] 1%nat false /\
    Closed.clocks fault=75%nat /\ Closed.status fault=1.
  Proof.
    split.
    - assert (V:usable trap) by (vm_compute;now repeat split).
      pose proof (end_to_end _ _ _ V BootTrap.trapping trap_ready) as H.
      assert (S0:Binary.start (BenchDemo.file trap)=Some (Exports.starts O)) by (vm_compute;reflexivity).
      assert (R:Session.released (BenchDemo.file trap) [(start,fault)]=false) by (vm_compute;reflexivity).
      now rewrite S0,R in H.
    - vm_compute. now split.
  Qed.
  Theorem denied:
    BenchBoot.rejection [] 9371 Install.BadBytes /\
    BenchBoot.rejection unfinished 119952 Install.BadBytes /\
    BenchBoot.rejection extension 127305 Install.BadBytes /\
    BenchBoot.rejection invalid 112440 Install.Invalid /\
    BenchBoot.rejection external 231192 Install.Unlinked /\
    BenchBoot.rejection segment 259492 Install.Segment /\
    BenchBoot.rejection over 309094 Install.Exhausted.
  Proof.
    repeat apply conj;apply BenchBoot.rejected;try reflexivity.
    - exact BootMalformed.empty.
    - exact BootMalformed.truncated.
    - exact BootMalformed.excluded.
    - exact BootValidation.limits.
    - exact BootLinkage.missing.
    - exact BootSegments.past_end.
    - exact BootValidation.locals.
  Qed.
  Theorem nonminimal:complete padded 108787 [] O true.
  Proof.
    assert (V:usable padded) by (vm_compute;now repeat split).
    assert (N:Binary.start (BenchDemo.file padded)=None) by (vm_compute;reflexivity).
    assert (S0:sequence padded true None []) by (constructor;auto).
    pose proof (end_to_end _ _ _ V BootEncoding.nonminimal S0) as H.
    unfold Session.released in H. now rewrite N in H.
  Qed.
  Definition key:Catalog.label:=([Byte.x61],[Byte.x62]).
  Definition imported:=Tf [] [].
  Definition wire:Claims.env:=[(key,Claims.Function imported)].
  Definition label j:Catalog.directory:=[(key,Exports.func j)].
  Definition ext_file:=match Binary.decode external with Some b=>b|_=>OpaquePayload.blank end.
  Theorem resolved {hf:eqtype.Equality.type} (h:host hf) (x:eqtype.Equality.sort (host_state h)) (s:store_record (eqtype.Equality.sort hf)) j f:
    nth_error (s_funcs s) j=Some f -> @cl_type hf f=imported ->
    forall a ds,Bench.served (N.to_nat 269018) ds ->
    exists z u,BenchBoot.issued h s (label j) wire external 1 catalog 269018 ext_file
      [ET_func imported] [] [(O,Claims.Function imported)] a ds z u [Exports.func j].
  Proof.
    intros E K a ds Q.
    assert (V:BenchBoot.inputs s (label j) wire external 1 catalog).
    { split;[vm_compute;reflexivity|]. split.
      - constructor;[|constructor]. split;[reflexivity|]. rewrite <-K. exact (Claims.fun_at s j f E).
      - split;[apply BootReplay.small;reflexivity|]. split;[reflexivity|apply BootReplay.small;reflexivity]. }
    assert (P:Compact.predict wire Receipt.cap external=Compact.Prepared ext_file
      [ET_func imported] [] [(O,Claims.Function imported)]) by (vm_compute;reflexivity).
    destruct (BenchBoot.grant h x _ _ _ _ _ _ V _ _ _ _ _ BootLinkage.provided P a ds Q)
      as [z [u [vs H]]].
    pose proof (proj1 (proj1 (proj2 (proj2 H)))) as R.
    inversion R as [|v t vs' us F L];subst. inversion L;subst.
    destruct F as [_ [r [I _]]]. injection I as M D. subst v. now exists z,u.
  Qed.
  Theorem data bs:length bs=16%nat ->
    let xs:=OpaquePayload.header++OpaquePayload.raw bs in
    forall a ds,Bench.served (N.to_nat 266227) ds ->
    exists z u,BenchBoot.local xs 266227 (OpaquePayload.with_data bs) [] a ds z u /\
      PayloadMemory.contents (Publication.commit empty_store_record [] xs 0 [] z)=OpaquePayload.raw bs.
  Proof.
    intros L xs a ds Q.
    pose proof (OpaquePayload.prepared OpaquePayload.header bs L eq_refl ltac:(discriminate)) as B.
    destruct (BenchBoot.accepted xs _ _ _ B (PayloadCheck.copied _ L)
      (OpaquePayload.active_answer _ L) a ds Q) as [z [u H]].
    exists z,u. split;[exact H|]. pose proof H as [_ [_ [[_ [_ [_ K]]] _]]].
    rewrite K. now apply PayloadMemory.stored.
  Qed.
End BootPaths.
