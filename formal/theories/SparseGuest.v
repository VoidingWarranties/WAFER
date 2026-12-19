(* SPDX-License-Identifier: Apache-2.0 *)
(* Build the exact initial closed guest without allocating either a list
   of null table slots or the WasmCert list of bytes. *)
From Sable Require Export SparseSegments ClosedSource.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module SparseGuest.
  Local Open Scope N_scope.
  Local Notation fresh:=empty_store_record.
  Local Notation inst0:=SparseSegments.instance.
  Local Notation before:=SparseSegments.before.
  Local Notation final:=SparseSegments.after.
  Local Notation heap:=SparseSegments.heap.
  Local Notation vector:=SparseSegments.vector.
  Local Notation E:=ClosedSource.E.host_function_eqType.
  Definition count m:=match mod_tables m with
    | []=>0|t::_=>lim_min (tt_limits (modtab_type t)) end.
  Definition limits m:=match mod_mems m with
    | []=>Build_limits 0 (Some 0)|l::_=>l end.
  Definition pages m:=lim_min (limits m).
  Definition maximum m:=match lim_max (limits m) with None=>65536|Some x=>x end.
  Definition functions m:=map (@Allocation.native E (inst0 m)) (mod_funcs m).
  Definition globals m:=map Allocation.glob (combine (mod_globals m) (Initializer.inits [] [] m)).
  Definition metadata m:ClosedSource.E.store_record:=Build_store_record (functions m) [] [] (globals m).
  Definition slot m:=Materialize.slot (metadata m) (inst0 m).
  Definition bytes m:=SparseSegments.memory (heap (inst0 m) (final m)).
  Definition entries m:=map (slot m) (table_data (vector (inst0 m) (final m))).
  Definition initialized m:=Instantiate.bounds fresh m []=true.
  Lemma size m:initialized m ->
    Declarations.len (table_data (vector (inst0 m) (final m)))=count m.
  Proof.
    intro H. pose proof (Segments.tables_stay _ _ _ (Segments.applied _ _ _ H)) as T.
    unfold count,SparseSegments.vector,Materialize.dispatch,Materialize.select.
    assert (J:inst_tab (inst0 m)=List.seq 0 (length (mod_tables m))) by reflexivity.
    assert (K:s_tables (before m)=map Allocation.table (map modtab_type (mod_tables m))) by reflexivity.
    change (PatchList.follow (Segments.table (inst0 m)) (s_tables (before m)) (s_tables (final m))) in T.
    rewrite K in T. rewrite J. destruct (mod_tables m) as [|t ts];[reflexivity|].
    destruct (T O (Allocation.table (modtab_type t)) eq_refl) as [u [U [A _]]].
    change (Declarations.len (table_data (nth O (s_tables (final m)) dummy_table))=lim_min (tt_limits (modtab_type t))).
    rewrite (@nth_error_nth _ _ _ _ dummy_table U).
    unfold Declarations.len. rewrite A. cbn [Allocation.table table_data].
    now rewrite repeat_length,N2Nat.id.
  Qed.
  Lemma preserved m:initialized m ->
    Segments.memory_ok (mem_mk (limits m)) (heap (inst0 m) (final m)).
  Proof.
    intro H. pose proof (Segments.memories_stay _ _ _ (Segments.applied _ _ _ H)) as T.
    unfold limits,SparseSegments.heap,Materialize.linear,Materialize.select.
    assert (J:inst_memory (inst0 m)=List.seq 0 (length (mod_mems m))) by reflexivity.
    assert (K:s_mems (before m)=map mem_mk (mod_mems m)) by reflexivity.
    change (PatchList.follow Segments.memory_ok (s_mems (before m)) (s_mems (final m))) in T.
    rewrite K in T. rewrite J. destruct (mod_mems m) as [|l ls];[now repeat split|].
    destruct (T O (mem_mk l) eq_refl) as [u [U A]].
    change (Segments.memory_ok (mem_mk l) (nth O (s_mems (final m)) (mem_mk (Build_limits 0 (Some 0))))).
    now rewrite (@nth_error_nth _ _ _ _ (mem_mk (Build_limits 0 (Some 0))) U).
  Qed.
  Lemma amount m:initialized m ->
    Declarations.len (bytes m)=65536*pages m /\
    mem_size (heap (inst0 m) (final m))=pages m /\ Linear.limit (heap (inst0 m) (final m))=maximum m.
  Proof.
    intro H. pose proof (preserved _ H) as V. destruct (Segments.preserve _ _ V) as [L [A _]].
    rewrite L,A. unfold bytes,SparseSegments.memory,Declarations.len.
    rewrite map_length.
    enough (K:N.of_nat (length (ml_data (mem_data (mem_mk (limits m)))))=65536*pages m /\
      mem_size (mem_mk (limits m))=pages m /\ Linear.limit (mem_mk (limits m))=maximum m).
    { exact (conj (eq_trans (f_equal N.of_nat (proj1 V)) (proj1 K)) (proj2 K)). }
    unfold mem_size,operations.mem_length,memory_list.mem_length.
    unfold mem_mk,memory_list.mem_make. cbn [mem_data ml_data]. rewrite repeat_length,N2Nat.id.
    change page_size with 65536. rewrite N.mul_comm,N.div_mul by discriminate. split;[apply N.mul_comm|].
    now split.
  Qed.
  Lemma labels m:initialized m ->
    s_funcs (final m)=functions m /\ s_globals (final m)=globals m.
  Proof.
    intros H. pose proof (Segments.applied _ _ _ H) as K.
    exact (conj (Segments.functions_stay _ _ _ K) (Segments.globals_stay _ _ _ K)).
  Qed.
  Lemma same m:initialized m ->
    map (Materialize.slot (final m) (inst0 m)) (table_data (vector (inst0 m) (final m)))=entries m.
  Proof.
    intro H. apply map_ext. intros [j|];[|reflexivity].
    unfold slot,Materialize.slot. rewrite (proj1 (labels _ H)). reflexivity.
  Qed.
  Definition build b idx args:=
    let m:=Binary.ast b in let i:=inst0 m in
    SparseBank.install (N.of_nat idx) (count m) (pages m) (maximum m) args
      (map (Materialize.global_slot (globals m)) (inst_globs i))
      [] (Descriptors.rows b [] (Deploy.types m))
      (map (TypeKeys.tag (inst_types i)) (inst_types i))
      (Binary.maps b) (SparseSegments.initialized_tables i (slot m) m)
      (SparseSegments.initialized_memory m).
  Definition cpu xs b:=ClosedSource.program xs b (final (Binary.ast b)).
  Local Opaque final mem_mk.
  Theorem exact xs b es idx args:Mvp.typing (Binary.ast b) [] es ->
    initialized (Binary.ast b) ->
    IndexRam.models (build b idx args) (image (cpu xs b idx args)).
  Proof.
    set (m:=Binary.ast b). intros [_ [_ [T [M _]]]] B.
    change (length (map modtab_type (mod_tables m))<=1)%nat in T.
    rewrite map_length in T.
    destruct (SparseSegments.singular m T M) as [F G].
    destruct (SparseSegments.prepare _ (slot m) F G B) as [U R].
    destruct (amount _ B) as [D [P Q]]. pose proof (size _ B) as C.
    assert (J:count m=N.of_nat (length (map (slot m) (table_data (vector (inst0 m) (final m))))))
      by (rewrite map_length;exact (eq_sym C)).
    pose proof (SparseBank.pack (N.of_nat idx) (count m) (pages m) (maximum m)
      args (map (Materialize.global_slot (globals m)) (inst_globs (inst0 m)))
      [] (Descriptors.rows b [] (Deploy.types m))
      (map (TypeKeys.tag (inst_types (inst0 m))) (inst_types (inst0 m)))
      (Binary.maps b) _ _ _ _ J (eq_sym D) U R) as K.
    unfold cpu,ClosedSource.program,Deploy.installed,Descriptors.load,Materialize.load.
    cbn [image]. unfold Materialize.view. fold m. fold (inst0 m).
    fold (heap (inst0 m) (final m)). fold (vector (inst0 m) (final m)).
    rewrite C,P,Q,(proj2 (labels _ B)),(same _ B).
    assert (H:Rows.keys (inst_globs (inst0 m))=[]) by apply Rows.direct.
    now rewrite H.
  Qed.
End SparseGuest.
