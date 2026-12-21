(* SPDX-License-Identifier: Apache-2.0 *)
(* These instructions act on signs even for signaling NaNs. *)
From WAFER Require Export FloatStart.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue NumericInstruction.
Module FloatSign.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition opcode (w:bool) fn:=(if w then 153 else 139)+fn.
  Definition abs := band F.raw_x (inv F.mask).
  Definition neg := bxor F.raw_x F.mask.
  Definition copy := bor abs (band F.raw_y F.mask).
  Lemma mask s : compute F.mask s pins=WasmWord.half (src (s Op)).
  Proof.
    unfold F.mask. rewrite Addresses.mux_run.
    change (truth (compute F.src64 s pins)) with (src (s Op)).
    destruct (src (s Op));reflexivity.
  Qed.
  Lemma x s w a :
    src (s Op)=w -> s Data=W.raw w a -> compute F.raw_x s pins=W.raw w a.
  Proof.
    intros X A. unfold F.raw_x. rewrite NumWords.masked.
    change (NumWords.select (src (s Op)) (s Data)=W.raw w a).
    rewrite X,A. apply WasmWord.select,W.bound.
  Qed.
  Lemma y s w a :
    src (s Op)=w -> s Y=W.raw w a -> compute F.raw_y s pins=W.raw w a.
  Proof.
    intros X A. unfold F.raw_y. rewrite NumWords.masked.
    change (NumWords.select (src (s Op)) (s Y)=W.raw w a).
    rewrite X,A. apply WasmWord.select,W.bound.
  Qed.
  Lemma fabs w a : app_unop (Unop_f UOF_abs) (W.val w a)=W.val w (W.signed w false a).
  Proof. destruct w;destruct a as [[]|[]|[] p P|[] m e E];reflexivity. Qed.
  Lemma fneg w a : app_unop (Unop_f UOF_neg) (W.val w a)=W.val w (W.signed w (negb (W.sign w a)) a).
  Proof. destruct w;destruct a as [[]|[]|[] p P|[] m e E];reflexivity. Qed.
  Lemma absolute w a :
    refines (opcode w 0) (one (W.val w a)) (BI_unop (W.ty w) (Unop_f UOF_abs)) 2
      (ok (W.val w (W.signed w false a))).
  Proof.
    apply lift;[destruct w;reflexivity|destruct w;reflexivity|rewrite <-fabs;apply rs_unop|].
    apply (FloatStart.direct _ _ _ abs);[destruct w;reflexivity|destruct w;reflexivity|
      destruct w;reflexivity|].
    intros s H A B0. assert (D:src (s Op)=w) by (rewrite H;destruct w;reflexivity).
    change (N.land (compute F.raw_x s pins) (white 64-compute F.mask s pins)=
      W.raw w (W.signed w false a)).
    rewrite (x _ w a D A),mask,D,W.resign. exact (W.unsigned w a).
  Qed.

  Theorem negate w a :
    refines (opcode w 1) (one (W.val w a)) (BI_unop (W.ty w) (Unop_f UOF_neg)) 2
      (ok (W.val w (W.signed w (negb (W.sign w a)) a))).
  Proof.
    apply lift;[destruct w;reflexivity|destruct w;reflexivity|rewrite <-fneg;apply rs_unop|].
    apply (FloatStart.direct _ _ _ neg);[destruct w;reflexivity|destruct w;reflexivity|
      destruct w;reflexivity|].
    intros s H A B0. assert (D:src (s Op)=w) by (rewrite H;destruct w;reflexivity).
    change (N.lxor (compute F.raw_x s pins) (compute F.mask s pins)=
      W.raw w (W.signed w (negb (W.sign w a)) a)).
    rewrite (x _ w a D A),mask,D. exact (W.toggle w a).
  Qed.
  Theorem copysign w a b :
    refines (opcode w 13) (two (W.val w a) (W.val w b)) (BI_binop (W.ty w) (Binop_f BOF_copysign)) 2
      (ok (W.val w (W.signed w (W.sign w b) a))).
  Proof.
    apply lift;[destruct w;reflexivity|destruct w;reflexivity|
      apply rs_binop_success;destruct w;reflexivity|].
    apply (FloatStart.direct _ _ _ copy);[destruct w;reflexivity|destruct w;reflexivity|
      destruct w;reflexivity|].
    intros s H A B0. assert (D:src (s Op)=w) by (rewrite H;destruct w;reflexivity).
    change (N.lor (N.land (compute F.raw_x s pins) (white 64-compute F.mask s pins))
      (N.land (compute F.raw_y s pins) (compute F.mask s pins))=
      W.raw w (W.signed w (W.sign w b) a)).
    rewrite (x _ w a D A),(y _ w b D B0),mask,D. exact (W.copy w a b).
  Qed.
End FloatSign.
