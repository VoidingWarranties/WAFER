(* SPDX-License-Identifier: Apache-2.0 *)
(* All bounded input blobs. No assertion that either input decodes,
   that the loader terminates, or that its answer is correct. *)
From Sable Require Export BootMemory.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module BootLaunch.
  Module M:=BootMemory.
  Module B0:=BootSource.
  Module C:=ClosedSource.
  Module U:=Deploy.
  Module S0:=StoreShape.
  Module E:=B0.E.
  Module D:=Declarations.
  Local Open Scope N_scope.
  Local Notation store:=E.store_record.
  Local Opaque B0.store B0.rom B0.inst mem_mk.
  Definition arguments x count y := B0.args (@D.len N x) count (@D.len N y).
  Definition loaded b x y := M.input (B0.store b) x y.
  Definition machine b x count y:=C.program B0.rom b (loaded b x y) O (arguments x count y).
  Definition snapshot p off xs :=
    forall j v,nth_error xs j=Some v ->
      Snapshot.data (image p) 4 (off+N.of_nat j)=v.
  Record launched b x count y : Prop := {
    ready:@Initial.ready E.host_function_eqType false (machine b x count y) (loaded b x y)
      (image (machine b x count y)) (arguments x count y) O B0.result;
    candidate:snapshot (machine b x count y) M.low x;
    catalog:snapshot (machine b x count y) M.mid y;
    abi:map Linear.raw (arguments x count y)=[D.len x;count;D.len y]
  }.
  Lemma word n : n<2^32 -> Linear.raw (WasmPilot.i32 (Z.of_N n))=n.
  Proof.
    intro H. change (Z.to_N (WasmWord.W32.unsigned (WasmWord.W32.repr (Z.of_N n)))=n).
    rewrite WasmWord.W32.unsigned_repr;[apply N2Z.id|].
    change WasmWord.W32.max_unsigned with 4294967295%Z. lia.
  Qed.
  Lemma args x count y : M.blob x -> count<2^32 -> M.blob y ->
    map Linear.raw (arguments x count y)=[D.len x;count;D.len y].
  Proof.
    intros [X _] N [Y _]. cbn [arguments B0.args map].
    unfold M.limit in X,Y. now rewrite !word by lia.
  Qed.
  Lemma kept (s:store) i m x y :
    s_mems s=[m] -> M.length0 m=M.size -> M.blob x -> M.blob y ->
    @Segments.kept E.host_function_eqType i s (M.input s x y).
  Proof.
    intros H L X Y. constructor;try reflexivity.
    - apply PatchList.same. intro. unfold Segments.table;auto.
    - cbn [M.input s_mems]. rewrite H. intros [|[|j]] a I;try discriminate.
      inversion I;subst. exists (M.load a x y). split;[reflexivity|now apply M.frame].
  Qed.
  Local Transparent B0.inst.
  Lemma zero b addr : nth_error (inst_funcs (B0.inst b)) O=Some addr -> addr=O.
  Proof.
    unfold B0.inst,Allocation.fresh. cbn [inst_funcs Catalog.functions ext_funcs
      seq.pmap map app empty_store_record s_funcs].
    destruct (length (mod_funcs (Binary.ast b)));[discriminate|inversion 1;reflexivity].
  Qed.
  Lemma run b es x count y :
    B0.checked b es -> M.blob x -> count<2^32 -> M.blob y ->
    launched b x count y.
  Proof.
    intros Q X N Y.
    pose proof (B0.placed _ _ Q) as H. destruct (M.reset _ H) as [bs [_ [Z G]]].
    pose proof (M.capacity _ Z) as L.
    pose proof (B0.entry _ _ (D.len x) count (D.len y) Q) as J.
    destruct (B0.valid _ _ Q) as [T [F [_ [W P]]]].
    pose proof (S0.retain _ _ _ _ (kept _ _ _ _ _ G L X Y) P) as U0.
    destruct (Catalog.right _ _ _ _ _ (S0.funcs _ _ _ U0) (proj2 J)) as [addr [K _]].
    rewrite (zero _ _ K) in K.
    assert (R:@Initial.ready E.host_function_eqType false (machine b x count y) (loaded b x y)
       (image (machine b x count y)) (arguments x count y) O B0.result).
    { exact (U.ready false empty_store_record (loaded b x y) B0.rom b [] es [] O _ _ _
        F (B0.parsed _ _ Q) T (Forall2_nil _) U0 W J K). }
    pose proof (World.memory_slots _ _ _ (Initial.heap _ _ _ _ _ _ _ R)) as V.
    assert (B1:tc_memory (declarations (machine b x count y))<>[]).
    { change (mod_mems (Binary.ast b)<>[]). rewrite (proj1 H). discriminate. }
    destruct (V B1) as [k [ks [m [E0 [Y0 T0]]]]].
    change (inst_memory (B0.inst b)=k::ks) in E0. rewrite (M.index _ H) in E0.
    inversion E0;subst k ks. cbn [loaded M.input s_mems] in Y0.
    rewrite G in Y0. inversion Y0;subst m.
    pose proof (Linear.agrees _ _ (Linear.valid _ _ T0)) as L0.
    destruct (M.exact _ _ _ L X Y) as [A [B _]]. constructor;[exact R| | |now apply args].
    - intros j v I. rewrite <-L0. now apply A.
    - intros j v I. rewrite <-L0. now apply B.
  Qed.
  Theorem arbitrary x count y :
    M.blob x -> count<2^32 -> M.blob y ->
    exists b es,B0.checked b es /\ launched b x count y.
  Proof.
    intros X N Y. destruct B0.verified as [b [es Q]].
    exists b,es. split;[assumption|exact (run _ _ _ _ _ Q X N Y)].
  Qed.
End BootLaunch.
