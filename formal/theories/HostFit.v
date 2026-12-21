(* SPDX-License-Identifier: Apache-2.0 *)
(* Executable constraints on deployment. All callback identities are
   supplied by the echo host. One memory and one table per instance
   remain the independent WebAssembly validity conditions. *)
From WAFER Require Export HostSpace Deploy.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module HostFit.
  Import HostPool.
  Local Open Scope N_scope.
  Local Notation len:=Declarations.len.
  Lemma external p m vs:HostSpace.valid p ->
    @StoreShape.external EchoHost.hf (state p) m vs.
  Proof.
    intros [M T]. constructor;intros k y J Y.
    - destruct (extract mem_mk (mems p) k y Y) as [l [I ->]].
      exact (proj1 (StoreShape.allocate_memory _ (proj1 (Forall_forall _ _) M _ I))).
    - destruct (extract table (tabs p) k y Y) as [l [I ->]].
      pose proof (proj1 (Forall_forall _ _) T _ I) as L.
      exact (proj1 (StoreShape.allocate_table _ (Build_table_type l ELT_funcref) L)).
  Qed.
  Lemma services p vs:@Descriptors.services EchoHost.hf true (state p) vs.
  Proof.
    intros k cl J H. destruct (extract function (funcs p) k cl H) as [t [_ ->]].
    split;[reflexivity|exists tt;reflexivity].
  Qed.
  Definition tiny t:=len (Descriptors.params t)<?65536.
  Definition room p (xs:list N) b is vs:=
    let m:=Binary.ast b in
    (len xs<?2^32) && (len (mod_types m)<?2^32) &&
    (len (Catalog.functions vs)+len (mod_funcs m)<=?Records.null) &&
    seq.all tiny (ext_t_funcs is++Deploy.types m) &&
    HostSpace.sane p.
  Theorem enough p xs b is vs:
    Mvp.space 32767 b -> room p xs b is vs=true ->
    @Deploy.fits EchoHost.hf true (state p) xs b is vs.
  Proof.
    intros L E. unfold room in E. rewrite !andb_true_iff,!N.ltb_lt,N.leb_le,HostSpace.checks in E.
    destruct E as [[[[X D] I] Q] H]. constructor;[exact X| |now apply external|apply services].
    constructor;[exact D| | |exact L].
    - cbn [Allocation.fresh inst_funcs]. unfold len in *.
      now rewrite app_length,seq_length,Nat2N.inj_add.
    - apply (proj1 (Mvp.every tiny Descriptors.short _ (fun _=>N.ltb_lt _ _))). exact Q.
  Qed.
End HostFit.
