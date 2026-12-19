(* SPDX-License-Identifier: Apache-2.0 *)
(* Compress the *actual* instantiated and populated 8 MiB boot memory
   to just its nonzero cells. Avoid computing millions of list cells. *)
From Sable Require Export BootLaunch.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module BootSparse.
  Local Open Scope N_scope.
  Local Notation len:=Declarations.len.
  Lemma hole {A:Type} (pre xs tail:list A) pad:
    PatchList.put (pre++repeat pad (length xs)++tail) (length pre) xs=pre++xs++tail.
  Proof.
    unfold PatchList.put.
    rewrite firstn_app,firstn_all,Nat.sub_diag,firstn_O,app_nil_r.
    rewrite skipn_app,skipn_all2 by lia. cbn [app].
    replace (length pre+length xs-length pre)%nat with (length xs) by lia.
    rewrite skipn_app,skipn_all2 by now rewrite repeat_length.
    now rewrite repeat_length,Nat.sub_diag.
  Qed.
  Definition gap {A:Type} (pad:A) (a b:N):=repeat pad (N.to_nat (b-a)).
  Definition add {A:Type} (pad:A) pre (a:N) xs:=pre++gap pad (len pre) a++xs.
  Definition reserve {A:Type} (pad:A) pre (n:N):=pre++gap pad (len pre) n.
  Lemma added {A} (pad:A) pre a xs:
    len pre<=a -> len (add pad pre a xs)=a+len xs.
  Proof.
    intro H. unfold add,gap,len in *. rewrite !app_length. rewrite repeat_length. lia.
  Qed.
  Lemma overwrite {A} (p:A) pre a xs n:len pre<=a -> a+len xs<=n ->
    PatchList.put (reserve p pre n) (N.to_nat a) xs=reserve p (add p pre a xs) n.
  Proof.
    intros Q H. unfold reserve. rewrite added by assumption.
    assert (N0:N.to_nat (n-len pre)=(N.to_nat (a-len pre)+length xs+N.to_nat (n-(a+len xs)))%nat)
      by (unfold len in *;lia).
    unfold add,gap. rewrite N0,!repeat_app.
    replace (N.to_nat a) with (length (pre++repeat p (N.to_nat (a-len pre))))
       by (rewrite app_length,repeat_length;unfold len in *;lia).
    rewrite !app_assoc. rewrite <-(app_assoc _ (repeat p (length xs)) _).
    rewrite hole. now rewrite !app_assoc.
  Qed.
  Definition payload bs:=Segments.buffer (BootSource.datum bs).
  Definition bytes:=BootMemory.bytes.
  Definition first bs:=add Byte.zero [] 1024 (payload bs).
  Definition second bs x:=add Byte.zero (first bs) BootMemory.low (BootMemory.encode x).
  Definition third bs x y:=add Byte.zero (second bs x) BootMemory.mid (BootMemory.encode y).
  Lemma data_size bs:length bs=137%nat ->len (payload bs)=137.
  Proof.
    intro L. unfold len,payload,Segments.buffer. rewrite map_length.
    cbn [BootSource.datum moddata_init]. now rewrite L.
  Qed.
  Lemma encoded x:len (BootMemory.encode x)=len x.
  Proof. unfold len,BootMemory.encode. now rewrite map_length. Qed.
  Lemma size1 bs:length bs=137%nat -> len (first bs)=1161.
  Proof. intro L. unfold first. rewrite added by discriminate. now rewrite data_size. Qed.
  Lemma size2 bs x:length bs=137%nat -> len (second bs x)=BootMemory.low+len x.
  Proof.
    intro L. unfold second. rewrite added by (rewrite (size1 _ L);discriminate).
    now rewrite encoded.
  Qed.
  Lemma blank:bytes (mem_mk BootSource.top)=reserve Byte.zero [] BootMemory.size.
  Proof.
    unfold bytes,BootMemory.bytes,mem_mk,memory_list.mem_make,reserve,gap.
    cbn [ml_data mem_data app]. reflexivity.
  Qed.
  Local Opaque mem_mk.
  Lemma initial bs:length bs=137%nat ->
    bytes (BootMemory.initial bs)=reserve Byte.zero (first bs) BootMemory.size.
  Proof.
    intro L. change (PatchList.put (bytes (mem_mk BootSource.top)) (N.to_nat 1024)
      (payload bs)=reserve Byte.zero (first bs) BootMemory.size).
    rewrite blank. apply overwrite;[discriminate|].
    rewrite (data_size bs L). discriminate.
  Qed.
  Lemma expand m a xs: bytes (BootMemory.overlay m a xs)=
      PatchList.put (bytes m) (N.to_nat a) (BootMemory.encode xs).
  Proof. reflexivity. Qed.
  Lemma image bs x y:length bs=137%nat -> BootMemory.blob x -> BootMemory.blob y ->
    bytes (BootMemory.load (BootMemory.initial bs) x y)=
    reserve Byte.zero (third bs x y) BootMemory.size.
  Proof.
    intros L [X0 _] [Y0 _]. unfold BootMemory.limit in *.
    unfold BootMemory.load. rewrite !expand,(initial _ L).
    assert (A0:len (first bs)<=BootMemory.low).
    { rewrite (size1 bs L). discriminate. }
    assert (B0:BootMemory.low+len (BootMemory.encode x)<=BootMemory.size).
    { rewrite encoded. unfold BootMemory.low,BootMemory.size. lia. }
    assert (C0:len (second bs x)<=BootMemory.mid).
    { rewrite (size2 bs x L). unfold BootMemory.low,BootMemory.mid. lia. }
    assert (D0:BootMemory.mid+len (BootMemory.encode y)<=BootMemory.size).
    { rewrite encoded. unfold BootMemory.mid,BootMemory.size. lia. }
    rewrite (overwrite _ _ _ _ _ A0 B0). apply overwrite;assumption.
  Qed.
  Lemma shift n a xs:Rows.sparse a (repeat 0 n++xs)=Rows.sparse (a+N.of_nat n) xs.
  Proof.
    revert a. induction n as [|n IH];intros a.
    - now rewrite N.add_0_r.
    - change (Rows.sparse (a+1) (repeat 0 n++xs)=Rows.sparse (a+N.of_nat (S n)) xs).
      rewrite IH. f_equal. lia.
  Qed.
  Lemma zero a n:Rows.sparse a (repeat 0 n)=[].
  Proof. rewrite <-(app_nil_r (repeat 0 n)),shift. reflexivity. Qed.
  Lemma glued a xs ys:Rows.sparse a (xs++ys)=
      Rows.sparse a xs++Rows.sparse (a+len xs) ys.
  Proof.
    revert a. induction xs as [|x xs IH];intros a;unfold len in *.
    - now rewrite N.add_0_r.
    - cbn [app Rows.sparse length]. rewrite IH.
      replace (a+1+N.of_nat (length xs)) with (a+N.of_nat (S (length xs))) by lia.
      destruct (x=?0);reflexivity.
  Qed.
  Definition packed xs:=Rows.sparse 0 (map Linear.octet xs).
  Lemma room pre a xs:len pre<=a ->
    packed (add Byte.zero pre a xs)=packed pre++Rows.sparse a (map Linear.octet xs).
  Proof.
    intro L. unfold packed,add,gap. rewrite !map_app,glued,map_repeat.
    change (Linear.octet Byte.zero) with 0. rewrite shift.
    rewrite N2Nat.id. unfold len in *. rewrite map_length.
    replace (0+N.of_nat (length pre)+(a-N.of_nat (length pre))) with a by lia.
    reflexivity.
  Qed.
  Lemma tail pre n:packed (reserve Byte.zero pre n)=packed pre.
  Proof.
    unfold packed,reserve,gap. rewrite map_app,map_repeat,glued.
    change (Linear.octet Byte.zero) with 0. now rewrite zero,app_nil_r.
  Qed.
  Lemma inverse xs:BootMemory.blob xs -> map Linear.octet (BootMemory.encode xs)=xs.
  Proof.
    intros [_ B]. unfold BootMemory.encode. induction B as [|x xs K X I];[reflexivity|].
    cbn [map]. rewrite I,Linear.write_byte,N.mod_small by assumption. reflexivity.
  Qed.
  Definition heap bs x y:=
    (Rows.sparse 1024 (map Linear.octet (payload bs))++Rows.sparse BootMemory.low x)
      ++Rows.sparse BootMemory.mid y.
  Theorem exact bs x y:length bs=137%nat -> BootMemory.blob x -> BootMemory.blob y ->
    packed (bytes (BootMemory.load (BootMemory.initial bs) x y))=heap bs x y.
  Proof.
    intros L X0 Y0. rewrite image,tail by assumption.
    unfold third. rewrite room.
    - unfold second. rewrite room.
      + unfold first. rewrite room by discriminate. rewrite !inverse by assumption. reflexivity.
      + rewrite (size1 bs L). discriminate.
    - rewrite (size2 bs x L). pose proof (proj1 X0).
      unfold BootMemory.low,BootMemory.mid,BootMemory.limit in *. lia.
  Qed.
End BootSparse.
