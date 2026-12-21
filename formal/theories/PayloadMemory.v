(* SPDX-License-Identifier: Apache-2.0 *)
(* The accepted data bytes, although never fetched by the loader,
   enter the actual WasmCert instance through the sealed source. *)
From WAFER Require Export OpaquePayload.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Import OpaquePayload.
Module PayloadMemory.
  Local Open Scope N_scope.
  Local Opaque mem_mk BootSeed.file BootLaunch.machine Publication.verdict.
  Local Notation E:=ClosedSource.E.host_function_eqType.
  Local Notation origin:=empty_store_record.
  Definition store bs:=Instantiate.after origin (Binary.ast (with_data bs)) [].
  Definition contents (s:ClosedSource.E.store_record) :=
    match s_mems s with
    | [m]=>map Linear.octet (firstn 16 (ml_data (mem_data m)))
    | _=>[] end.
  Lemma identity b:Linear.octet (bytes.compcert_byte_of_byte b)=Byte.to_N b.
  Proof. destruct b;reflexivity. Qed.
  Definition initial:=mem_mk (Build_limits 1 None).
  Definition offset:=Wasm_int.int_of_Z i32m 0.
  Lemma mem bs:s_mems (store bs)=[Segments.write initial offset (snd (record bs))].
  Proof.
    set (m:=Binary.ast (with_data bs)).
    set (i:=Allocation.fresh origin m []).
    change (s_mems (init_mems E (Instantiate.before origin m []) i [N_of_int offset]
      [snd (record bs)])=[Segments.write initial offset (snd (record bs))]).
    assert (L:s_mems (Instantiate.before origin m [])=[initial]) by reflexivity.
    assert (K:inst_memory i=[O]) by reflexivity.
    unfold init_mems. cbn [combine fold_left].
    unfold init_mem. rewrite L,K,MemoryStep.nat_pages,ssrnat.addnE. reflexivity.
  Qed.
  Lemma stored bs:length bs=16%nat -> contents (store bs)=raw bs.
  Proof.
    intros L. unfold contents. rewrite mem. unfold Segments.write,Segments.buffer,PatchList.put.
    change (N.to_nat (N_of_int offset)) with O. cbn [record snd moddata_init ml_data mem_data]. rewrite firstn_O,app_nil_l.
    rewrite firstn_app,map_length,L,Nat.sub_diag,firstn_O,app_nil_r.
    replace 16%nat with (length (map bytes.compcert_byte_of_byte bs)) by now rewrite map_length,L.
    rewrite firstn_all,map_map. unfold raw. apply map_ext,identity.
  Qed.
  Theorem installed bs k:length bs=16%nat ->
    let xs:=header++raw bs in
    BootReplay.delivered xs 0 [] k 1 ->
    exists z,BootReplay.finished xs 0 [] k z /\
      Publication.verdict xs 0 [] z=Some (Compact.Prepared (with_data bs) [] [] []) /\
      Publication.issued ClosedSource.E.host_instance origin [] [] xs 0 [] (with_data bs)
        z [] [] [] [] /\
      contents (Publication.commit origin [] xs 0 [] z)=raw bs.
  Proof.
    intros L xs W. destruct (BootReplay.prepared _ _ _ _ W)
      as [z [A [b [is [es [us V]]]]]].
    pose proof (proj1 (proj1 (Publication.exact xs 0 [] z [] _ eq_refl) V)) as P.
    change (BootVariation.reference (header++raw bs)=Compact.Prepared b is es us) in P.
    rewrite (active_answer _ L) in P. injection P as <- <- <- <-.
    assert (H:Claims.synced origin [] []) by constructor.
    destruct (proj1 (proj1 (Publication.agreement origin [] [] xs 0 [] eq_refl H z _ ) V))
      as [vs [F [_ T]]]. inversion F;subst vs.
    assert (C:Publication.commit origin [] xs 0 [] z=store bs).
    { unfold Publication.commit. rewrite V,T. reflexivity. }
    exists z. split;[exact A|]. split;[exact V|]. split.
    - split;[constructor|]. split;[exact T|]. split;[|exact C].
      apply (Install.exact ClosedSource.E.host_instance tt) in T. exact T.
    - rewrite C. now apply stored.
  Qed.
End PayloadMemory.
