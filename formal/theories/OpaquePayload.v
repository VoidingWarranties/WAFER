(* SPDX-License-Identifier: Apache-2.0 *)
(* Skip a custom payload, and copy an active data payload. Both
   contents are arbitrary bytes. Only the latter contributes to the
   instance, and only the source range appears in the journal. *)
From WAFER Require Export BootVariation.
From Wasm Require Import datatypes operations.
From Coq Require Import List NArith Lia Bool.
Import ListNotations Reader Consumption BootVariation.
Module OpaquePayload.
  Local Open Scope N_scope.
  Local Notation len:=Declarations.len.
  Definition raw:=map Byte.to_N.
  Definition blanks:=repeat 0 16.
  Definition extra:=Binary.preamble++[0;17;0].
  Definition header:=Binary.preamble++[5;3;1;0;1;11;22;1;0;65;0;11;16].
  Definition blank:=Binary.File [] [] [] [] [] [] [] None [] [] [].
  Definition with_data body:=Binary.File [] [] [] [] [Build_limits 1 None] [] [] None [] []
    [(21,Build_module_data (Mk_memidx O) [BI_const (WasmPilot.i32 0)] body)].
  Lemma bytes bs pc0:
    many (length bs) byte (at_byte pc0 (raw bs))=Some (raw bs,at_byte (pc0+len bs) []).
  Proof.
    unfold len. revert pc0. induction bs as [|b bs IH];intros pc0;[now rewrite N.add_0_r|].
    cbn [length many]. apply then_read. exists (Byte.to_N b),(at_byte (N.succ pc0) (raw bs)).
    split.
    - cbn [byte raw rest pc map]. replace (Byte.to_N b<?256) with true by
        (symmetry;apply N.ltb_lt;pose proof (Byte.to_N_bounded b);lia). reflexivity.
    - replace (pc0+N.of_nat (S (length bs))) with (N.succ pc0+N.of_nat (length bs)) by lia.
      apply then_read. exists (raw bs),(at_byte (N.succ pc0+N.of_nat (length bs)) []). now split.
  Qed.
  Lemma octets bs pc0:
    many (length bs) Utf8.octet (at_byte pc0 (raw bs))=Some (bs,at_byte (pc0+len bs) []).
  Proof.
    unfold len. revert pc0. induction bs as [|b bs IH];intros pc0;[now rewrite N.add_0_r|].
    cbn [length many]. apply then_read. exists b,(at_byte (N.succ pc0) (raw bs)). split.
    - apply Utf8.encoded. cbn [byte raw rest pc map]. replace (Byte.to_N b<?256) with true by
        (symmetry;apply N.ltb_lt;pose proof (Byte.to_N_bounded b);lia). reflexivity.
    - replace (pc0+N.of_nat (S (length bs))) with (N.succ pc0+N.of_nat (length bs)) by lia.
      apply then_read. exists bs,(at_byte (N.succ pc0+N.of_nat (length bs)) []). now split.
  Qed.
  Lemma length16 bs:length bs=16%nat -> len bs=16 /\ len (raw bs)=16.
  Proof. intros L. unfold len,raw. rewrite map_length,L. now split. Qed.
  Lemma skip bs:length bs=16%nat ->
    Sections.custom (at_byte 8 (0::17::0::raw bs))=Some (tt,at_byte 27 []).
  Proof.
    intro L. pose proof (bytes bs 11) as K. rewrite L,(proj1 (length16 _ L)) in K.
    change (bind (many 16 byte) (fun _=>ret tt) (at_byte 11 (raw bs))=Some (tt,at_byte 27 [])).
    unfold bind at 1. now rewrite K.
  Qed.
  Lemma custom bs:length bs=16%nat -> Binary.decode (extra++raw bs)=Some blank.
  Proof.
    intro L. apply Binary.exact. unfold Binary.source.
    replace (len (extra++raw bs)) with 27 by
      (unfold len,raw;rewrite app_length,map_length,L;reflexivity).
    eapply Binary.grammar with (b0:=at_byte 8 (0::17::0::raw bs))
      (b1:=at_byte 27 []).
    - reflexivity.
    - exists (at_byte 27 []). split.
      + eapply Sections.step;[exact (skip _ L)|]. constructor. reflexivity.
      + left. now repeat split.
    - all: try (apply Sections.field;reflexivity).
    all:try (constructor;reflexivity);reflexivity.
  Qed.
  Definition record bs:=(21,Build_module_data (Mk_memidx O) [BI_const (WasmPilot.i32 0)] bs).
  Lemma datum bs:length bs=16%nat ->
    Declarations.data (at_byte 16 (0::65::0::11::16::raw bs))=Some (record bs,at_byte 37 []).
  Proof.
    intro L. unfold Declarations.data. apply then_read.
    eexists (O: nat),(at_byte 17 (65::0::11::16::raw bs)). split;[reflexivity|].
    apply then_read. exists ([BI_const (WasmPilot.i32 0)],[]),(at_byte 20 (16::raw bs)).
    split;[reflexivity|]. apply then_read. exists (21,bs),(at_byte 37 []). split;[|reflexivity].
    unfold Declarations.located. apply then_read. exists bs,(at_byte 37 []). split.
    - change (many 16 Utf8.octet (at_byte 21 (raw bs))=Some (bs,at_byte 37 [])).
      pose proof (octets bs 21) as K. rewrite L,(proj1 (length16 _ L)) in K. exact K.
    - unfold bind,ret. rewrite (proj1 (length16 _ L)). reflexivity.
  Qed.
  Definition suffix bs:=11::22::1::0::65::0::11::16::raw bs.
  Lemma section bs:length bs=16%nat ->
    Sections.item 11 (vector32 Declarations.data) [] (at_byte 13 (suffix bs)) [record bs]
      (at_byte 37 []).
  Proof.
    intro L. exists (at_byte 13 (suffix bs)). split;[constructor;reflexivity|]. right.
    unfold Reader.section,sized. apply then_read.
    exists tt,(at_byte 14 (tl (suffix bs))). split;[reflexivity|].
    apply then_read. exists 22,(at_byte 15 (tl (tl (suffix bs)))). split;[reflexivity|].
    apply then_read. exists 15,(at_byte 15 (tl (tl (suffix bs)))). split;[reflexivity|].
    apply then_read. exists [record bs],(at_byte 37 []). split;[|reflexivity].
    change (many 1 Declarations.data (at_byte 16 (0::65::0::11::16::raw bs))=
      Some ([record bs],at_byte 37 [])).
    cbn [many]. apply then_read. exists (record bs),(at_byte 37 []). split;[now apply datum|reflexivity].
  Qed.
  Lemma data bs:length bs=16%nat -> Binary.decode (header++raw bs)=Some (with_data bs).
  Proof.
    intro L. apply Binary.exact. unfold Binary.source.
    replace (len (header++raw bs)) with 37 by
      (unfold len,raw;rewrite app_length,map_length,L;reflexivity).
    eapply Binary.grammar with (b0:=at_byte 8 (5::3::1::0::1::suffix bs))
      (b5:=at_byte 13 (suffix bs)) (b10:=at_byte 13 (suffix bs)) (b11:=at_byte 37 []).
    all: first [reflexivity|apply Sections.field;reflexivity|exact (section _ L)|constructor;reflexivity].
  Qed.
  Lemma custom_answer bs:length bs=16%nat ->
    reference (extra++raw bs)=Compact.Prepared blank [] [] [].
  Proof.
    intro L. unfold reference,Compact.predict,Mvp.examine. rewrite (custom bs L). reflexivity.
  Qed.
  Lemma active_answer bs:length bs=16%nat ->
    reference (header++raw bs)=Compact.Prepared (with_data bs) [] [] [].
  Proof.
    intro L. unfold reference,Compact.predict,Mvp.examine. rewrite (data bs L).
    change ((if (len bs<=?65536) && true then Compact.Prepared (with_data bs) [] [] []
      else Compact.Rejected Install.Segment)=Compact.Prepared (with_data bs) [] [] []).
    now rewrite (proj1 (length16 _ L)).
  Qed.
  Lemma visible bs:length bs=16%nat ->
    Journal.rows (with_data bs) []=Journal.rows (with_data (repeat Byte.x00 16)) [].
  Proof.
    intro L. unfold Journal.rows,Journal.data.
    cbn [with_data Binary.data map moddata_init combine Compact.data Binary.ast mod_data snd].
    now rewrite (proj1 (length16 _ L)).
  Qed.
  Lemma prepared pre bs:
    length bs=16%nat -> BootReplay.bounded pre=true -> len pre<=21 ->
    BootMemory.blob (pre++raw bs).
  Proof.
    intros L X P. apply BootReplay.small in X. destruct X as [_ A].
    split.
    - unfold len,raw,BootMemory.limit in *. rewrite app_length,map_length,L. lia.
    - apply Forall_app. split;[exact A|]. apply Forall_map. apply Forall_forall.
      intros b _. pose proof (Byte.to_N_bounded b). lia.
  Qed.
  Lemma size pre bs:length bs=16%nat -> len (pre++raw bs)=len (pre++blanks).
  Proof.
    intro L. unfold len,raw,blanks. now rewrite !app_length,map_length,L,repeat_length.
  Qed.
  Lemma custom_match bs:length bs=16%nat -> matches (extra++blanks) (extra++raw bs).
  Proof.
    intros L o. change (Receipt.agrees (extra++blanks) o (Compact.Prepared blank [] [] []) ->
      Receipt.agrees (extra++raw bs) o (reference (extra++raw bs))).
    rewrite (custom_answer _ L). cbn [Receipt.agrees]. rewrite (size _ _ L). auto.
  Qed.
  Lemma active_match bs:length bs=16%nat -> matches (header++blanks) (header++raw bs).
  Proof.
    intros L o. change (Receipt.agrees (header++blanks) o
      (Compact.Prepared (with_data (repeat Byte.x00 16)) [] [] []) ->
      Receipt.agrees (header++raw bs) o (reference (header++raw bs))).
    rewrite (active_answer _ L). cbn [Receipt.agrees]. rewrite (size _ _ L),(visible _ L). auto.
  Qed.
  Lemma accepted pre bs k b:
    length bs=16%nat -> BootReplay.bounded pre=true -> len pre<=21 ->
    reference (pre++raw bs)=Compact.Prepared b [] [] [] ->
    matches (pre++blanks) (pre++raw bs) -> audit pre blanks [] k=true ->
    BootReplay.delivered (pre++raw bs) 0 [] k 1.
  Proof.
    intros L V I R G A. apply deliver.
    - exact (prepared pre bs L V I).
    - now rewrite R.
    - pose proof (proj2 (length16 _ L)) as W.
      assert (T:high pre blanks<=BootMemory.journal).
      { unfold high,low,BootMemory.journal,BootMemory.low.
        change (len pre<=21) in I. change (len blanks) with 16. lia. }
      pose proof (switch pre blanks (raw bs) [] k (eq_sym W) T) as U.
      rewrite !app_nil_r in U. exact (U G A).
  Qed.
End OpaquePayload.
