(* SPDX-License-Identifier: Apache-2.0 *)
(* Build the boot heap from the WasmCert store. The two bounded
   input windows are separate from the report, journal and data. *)
From Sable Require Export BootSource.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module BootMemory.
  Local Open Scope N_scope.
  Module S0:=BootSource.
  Module E:=S0.E.
  Module A:=Allocation.
  Module D:=Declarations.
  Module P:=PatchList.
  Module G:=Segments.
  Local Notation store:=E.store_record.
  Definition fields:=1168.
  Definition low:=1200.
  Definition mid:=1049776.
  Definition journal:=2098352.
  Definition limit:=2^20.
  Definition size:=2^23.
  Definition bytes m:=ml_data (mem_data m).
  Definition length0 m:=D.len (bytes m).
  Definition blob xs := D.len xs<=limit /\ Forall (fun x=>x<256) xs.
  Definition encode (xs:list N):=map (fun x=>Byte.repr (Z.of_N x)) xs.
  Definition overlay (m:memory) off xs :=
    Build_memory (Build_memory_list (ml_init (mem_data m))
      (P.put (bytes m) (N.to_nat off) (encode xs))) (mem_max_opt m).
  Definition load m x y:=overlay (overlay m low x) mid y.
  Definition input (s:store) x y : store :=
    Build_store_record (s_funcs s) (s_tables s) (map (fun m=>load m x y) (s_mems s)) (s_globals s).
  Definition initial bs:=G.write (mem_mk S0.top) (Wasm_int.int_of_Z i32m 1024) (S0.datum bs).
  Lemma new_memory t : length0 (mem_mk t)=page_size * lim_min t.
  Proof.
    unfold length0,D.len,bytes,mem_mk,memory_list.mem_make. cbn [mem_data ml_data].
    now rewrite repeat_length,N2Nat.id.
  Qed.
  Local Opaque mem_mk.
  Lemma unchanged (s:store) i ds es :
    s_mems (init_tabs E.host_function_eqType s i ds es)=s_mems s.
  Proof.
    exact (eq_sym (proj1 (proj2 (instantiation_properties.init_tabs_preserve
      E.host_function_eqType s i ds es _ eq_refl)))).
  Qed.
  Lemma index b : S0.layout b -> inst_memory (S0.inst b)=[O].
  Proof.
    intros [L _]. unfold S0.inst,A.fresh. cbn [inst_memory]. now rewrite L.
  Qed.
  Lemma before b : S0.layout b ->
    s_mems (Instantiate.before empty_store_record (Binary.ast b) [])=[mem_mk S0.top].
  Proof.
    intros [L _]. unfold Instantiate.before,A.extend. cbn [s_mems]. now rewrite L.
  Qed.
  Lemma only (s:store) i n bs m :
    s_mems s=[m] -> inst_memory i=[O] ->
    s_mems (init_mems E.host_function_eqType s i [N_of_int n] [S0.datum bs])=
      [G.write m n (S0.datum bs)].
  Proof.
    intros L H. unfold init_mems. cbn [combine fold_left].
    unfold init_mem. rewrite L,H,MemoryStep.nat_pages,ssrnat.addnE.
    reflexivity.
  Qed.
  Lemma reset b : S0.layout b ->
    exists bs,mod_data (Binary.ast b)=[S0.datum bs] /\ length bs=137%nat /\
      s_mems (S0.store b)=[initial bs].
  Proof.
    intro Z0. destruct (proj2 Z0) as [bs [D0 L]].
    exists bs. split;[exact D0|]. split;[exact L|].
    unfold S0.store,Instantiate.after,Initializer.data. rewrite D0.
    apply (only _ _ (Wasm_int.int_of_Z i32m 1024) bs (mem_mk S0.top));[rewrite unchanged;apply before|apply index];exact Z0.
  Qed.
  Lemma capacity bs : length bs=137%nat -> length0 (initial bs)=size.
  Proof.
    intro L. unfold initial.
    pose proof (G.written (mem_mk S0.top) (Wasm_int.int_of_Z i32m 1024) (S0.datum bs)) as K.
    assert (B:length0 (mem_mk S0.top)=size).
    { rewrite new_memory. reflexivity. }
    assert (J:D.len (moddata_init (S0.datum bs))=137).
    { unfold D.len. cbn [S0.datum moddata_init]. now rewrite L. }
    rewrite J in K. change (memory_list.mem_length (mem_data (mem_mk S0.top))) with
      (length0 (mem_mk S0.top)) in K. rewrite B in K.
    specialize (K ltac:(vm_compute;discriminate)).
    unfold length0,D.len,bytes in B|-*. rewrite (proj1 K). exact B.
  Qed.
  Lemma length_ok m off xs : off+D.len xs<=length0 m ->
    (N.to_nat off+length (encode xs)<=length (bytes m))%nat.
  Proof.
    unfold length0,D.len,encode. rewrite map_length. lia.
  Qed.
  Lemma preserved m off xs : off+D.len xs<=length0 m ->
    G.memory_ok m (overlay m off xs).
  Proof. intro H. split;[exact (P.length_ok _ _ _ (length_ok m off xs H))|now split]. Qed.
  Lemma writes m off xs j : off+D.len xs<=length0 m ->
    nth_error (bytes (overlay m off xs)) (N.to_nat j)=
      if (off<=?j)&&(j<?off+D.len xs) then nth_error (encode xs) (N.to_nat (j-off))
      else nth_error (bytes m) (N.to_nat j).
  Proof.
    intro H. unfold overlay,bytes. cbn [mem_data ml_data].
    rewrite (P.writes _ _ _ _ (length_ok _ _ _ H)),N2Nat.inj_sub.
    unfold encode,D.len. rewrite map_length.
    destruct (N.leb_spec0 off j), (N.ltb_spec0 j (off+N.of_nat (length xs))),
      (Nat.leb_spec0 (N.to_nat off) (N.to_nat j)),
      (Nat.ltb_spec0 (N.to_nat j) (N.to_nat off+length xs));try reflexivity;lia.
  Qed.
  Lemma size_ok m m' : G.memory_ok m m' -> length0 m'=length0 m.
  Proof. intros [H _]. unfold length0,D.len,bytes. now rewrite H. Qed.
  Lemma frame m x y : length0 m=size -> blob x -> blob y ->
    G.memory_ok m (load m x y).
  Proof.
    intros L [X _] [Y _]. unfold limit in *.
    pose proof (preserved m low x ltac:(unfold low;rewrite L;unfold size;lia)) as A0.
    pose proof (size_ok _ _ A0) as K.
    pose proof (preserved (overlay m low x) mid y
      ltac:(rewrite K,L;unfold mid,size;lia)) as B0.
    unfold load,G.memory_ok in *. intuition congruence.
  Qed.
  Definition covers off xs m :=
    forall i n,nth_error xs i=Some n -> Linear.peek (mem_data m) (off+N.of_nat i)=n.
  Lemma octet xs i v : blob xs -> nth_error xs i=Some v ->
    nth_error (encode xs) i=Some (Byte.repr (Z.of_N v)) /\
    Linear.octet (Byte.repr (Z.of_N v))=v.
  Proof.
    intros [_ K] I. split.
    - unfold encode. now rewrite nth_error_map,I.
    - rewrite Linear.write_byte. apply N.mod_small.
      exact (proj1 (Forall_forall _ _) K _ (nth_error_In _ _ I)).
  Qed.
  Theorem exact m x y : length0 m=size -> blob x -> blob y ->
    covers low x (load m x y) /\ covers mid y (load m x y) /\
    forall j, j<low \/ mid+limit<=j ->
      Linear.peek (mem_data (load m x y)) j=Linear.peek (mem_data m) j.
  Proof.
    intros L X Y. unfold load.
    assert (U:low+D.len x<=length0 m).
    { rewrite L. pose proof (proj1 X). unfold low,limit,size in *. lia. }
    assert (V:mid+D.len y<=length0 (overlay m low x)).
    { rewrite (size_ok _ _ (preserved _ _ _ U)),L. pose proof (proj1 Y). unfold mid,limit,size in *. lia. }
    unfold covers,Linear.peek,memory_list.mem_lookup. fold bytes.
    split.
    - intros i v I. rewrite (writes _ _ _ _ V),(writes _ _ _ _ U).
      destruct (octet _ _ _ X I) as [E K]. pose proof (Variables.present _ _ _ I) as H.
      pose proof (proj1 X) as W. unfold Variables.indexed in H.
      assert (A0:mid<=?low+N.of_nat i=false) by (apply N.leb_gt;unfold low,mid,D.len,limit in *;lia).
      assert (B0:low<=?low+N.of_nat i=true) by (apply N.leb_le;lia).
      assert (D0:low+N.of_nat i<?low+D.len x=true) by (apply N.ltb_lt;unfold D.len;lia).
      rewrite A0,B0,D0,N.add_comm,N.add_sub,Nat2N.id. cbn [andb]. now rewrite E.
    - split.
      + intros i v I. rewrite (writes _ _ _ _ V).
        destruct (octet _ _ _ Y I) as [E K]. pose proof (Variables.present _ _ _ I) as H.
        unfold Variables.indexed in H.
        assert (B0:mid<=?mid+N.of_nat i=true) by (apply N.leb_le;lia).
        assert (D0:mid+N.of_nat i<?mid+D.len y=true) by (apply N.ltb_lt;unfold D.len;lia).
        rewrite B0,D0,(N.add_comm mid),N.add_sub,Nat2N.id. cbn [andb]. now rewrite E.
      + intros j R0. rewrite (writes _ _ _ _ V),(writes _ _ _ _ U).
        pose proof (proj1 X) as W. pose proof (proj1 Y) as K.
        assert (B0:((mid<=?j)&&(j<?mid+D.len y))=false).
        { rewrite andb_false_iff,N.leb_gt,N.ltb_ge. unfold low,mid in R0|-*. lia. }
        assert (B1:((low<=?j)&&(j<?low+D.len x))=false).
        { rewrite andb_false_iff,N.leb_gt,N.ltb_ge. unfold low,mid in R0|-*. lia. }
        now rewrite B0,B1.
  Qed.
End BootMemory.
