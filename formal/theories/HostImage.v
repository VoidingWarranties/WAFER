(* SPDX-License-Identifier: Apache-2.0 *)
(* Sparse materialization of hosted instances. Function closures,
   globals and descriptors are small. Neither the initial data bytes
   nor the null table slots are enumerated by the controller. *)
From WAFER Require Export HostPatch.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module HostImage.
  Local Open Scope N_scope.
  Import HostPool HostPatch.
  Definition functions p m vs:=map function (funcs p)++
    map (@Allocation.native EchoHost.hf (instance p m vs)) (mod_funcs m).
  Definition globals p m vs:=globs p++
    map Allocation.glob (combine (mod_globals m) (Initializer.inits (globs p) vs m)).
  Definition metadata p m vs:EchoHost.store:=
    Build_store_record (functions p m vs) [] [] (globals p m vs).
  Definition slot p m vs:=Materialize.slot (metadata p m vs) (instance p m vs).
  Definition size p m vs:=lim_min (tab p m vs).
  Lemma labels p m vs:initialized p m vs ->
    s_funcs (final p m vs)=functions p m vs /\ s_globals (final p m vs)=globals p m vs.
  Proof.
    intro B. unfold functions. rewrite fresh.
    split;[exact (Segments.functions_stay _ _ _ (preserve _ _ _ B))
          |exact (Segments.globals_stay _ _ _ (preserve _ _ _ B))].
  Qed.
  Lemma same p m vs:initialized p m vs ->
    Materialize.slot (final p m vs) (instance p m vs)=slot p m vs.
  Proof.
    intro B. unfold slot,Materialize.slot. rewrite (proj1 (labels _ _ _ B)). reflexivity.
  Qed.
  Definition build p b is vs idx args:=
    let m:=Binary.ast b in let i:=instance p m vs in
    SparseBank.install (N.of_nat idx) (size p m vs) (pages p m vs) (maximum p m vs) args
      (map (Materialize.global_slot (globals p m vs)) (inst_globs i))
      (Rows.keys (inst_globs i))
      (Descriptors.rows b is (Deploy.types m))
      (map (TypeKeys.tag (inst_types i)) (inst_types i))
      (Binary.maps b) (tab_patch p m vs (slot p m vs)) (mem_patch p m vs).
  Definition cpu p xs b is vs:=Deploy.installed (state p) xs b is vs (final p (Binary.ast b) vs).
  Local Opaque final mem_mk.
  Theorem exact p xs b is vs es idx args:
    let m:=Binary.ast b in Mvp.typing m is es -> shape p m vs is -> initialized p m vs ->
    IndexRam.models (build p b is vs idx args) (image (cpu p xs b is vs idx args)).
  Proof.
    intros m T Y B. set (i:=instance p m vs).
    destruct (prepare _ _ _ _ _ (slot p m vs) T Y B) as [U R].
    destruct (amount _ _ _ _ Y B) as [D [P Q]]. pose proof (count _ _ _ _ Y B) as C.
    assert (J:size p m vs=N.of_nat
      (length (map (slot p m vs) (table_data (SparseSegments.vector i (final p m vs))))))
      by (rewrite map_length;exact (eq_sym C)).
    pose proof (SparseBank.pack (N.of_nat idx) (size p m vs) (pages p m vs) (maximum p m vs)
      args (map (Materialize.global_slot (globals p m vs)) (inst_globs i))
      (Rows.keys (inst_globs i))
      (Descriptors.rows b is (Deploy.types m))
      (map (TypeKeys.tag (inst_types i)) (inst_types i))
      (Binary.maps b) _ _ _ _ J D U R) as K.
    unfold cpu,Deploy.installed,Descriptors.load,Materialize.load.
    cbn [image]. unfold Materialize.view. fold m. rewrite <-fresh.
    fold (SparseSegments.heap (instance p m vs) (final p m vs)).
    fold (SparseSegments.vector (instance p m vs) (final p m vs)).
    rewrite C,P,Q,(proj2 (labels _ _ _ B)),(same _ _ _ B). exact K.
  Qed.
  Lemma entry p xs b is vs idx args:
    let m:=Binary.ast b in shape p m vs is -> initialized p m vs ->
    Snapshot.data (image (cpu p xs b is vs idx args)) 0 0=
      Records.pair (N.of_nat idx) (size p m vs).
  Proof.
    intros m Y B. pose proof (count _ _ _ _ Y B) as C.
    unfold size. rewrite <-C. unfold Snapshot.data.
    cbn [image cpu Deploy.installed Descriptors.load Materialize.load Rows.pack].
    fold m. rewrite <-fresh. reflexivity.
  Qed.
End HostImage.
