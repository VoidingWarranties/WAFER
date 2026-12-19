(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export FloatCompare.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue NumericInstruction.
Module FloatSpecial.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module B:=FloatFields.
  Module O:=FloatOrder.
  Module C:=FloatCompare.
  Lemma qnan s w : dst (s Op)=w -> compute F.qnan s pins=W.raw w (W.qnan w).
  Proof.
    intro A. unfold F.qnan. rewrite Addresses.mux_run.
    change (truth (compute F.dst64 s pins)) with (dst (s Op)).
    rewrite A. destruct w;reflexivity.
  Qed.
  Lemma zero s w x b :
    dst (s Op)=w -> compute x s pins=flag b ->
    compute (F.zero x) s pins=W.raw w (W.zero w b).
  Proof.
    intros A E.
    change ((if dst (s Op) then compute x s pins*2^63+0 else compute x s pins*2^31+0)
      =W.raw w (W.zero w b)).
    rewrite A,E. destruct w,b;reflexivity.
  Qed.
  Lemma infinity s w x b :
    dst (s Op)=w -> compute x s pins=flag b ->
    compute (F.infinity x) s pins=W.raw w (W.infinity w b).
  Proof.
    intros A E.
    change ((if dst (s Op) then compute x s pins*2^63+2047*2^52
      else compute x s pins*2^31+255*2^23)=W.raw w (W.infinity w b)).
    rewrite A,E. destruct w,b;reflexivity.
  Qed.
  Lemma sx s w a : B.has s w Logic.x a -> compute F.sx s pins=flag (W.sign w a).
  Proof. apply B.sign. Qed.
  Lemma sy s w a : B.has s w Logic.y a -> compute F.sy s pins=flag (W.sign w a).
  Proof. apply B.sign. Qed.
  Lemma nx s w a : B.has s w Logic.x a -> compute F.nx s pins=flag (W.nan w a).
  Proof. apply B.isnan. Qed.
  Lemma ny s w a : B.has s w Logic.y a -> compute F.ny s pins=flag (W.nan w a).
  Proof. apply B.isnan. Qed.
  Lemma zx s w a : B.has s w Logic.x a -> compute F.zx s pins=flag (B.zero w a).
  Proof. apply B.iszero. Qed.
  Lemma zy s w a : B.has s w Logic.y a -> compute F.zy s pins=flag (B.zero w a).
  Proof. apply B.iszero. Qed.
  Lemma ex s w a : B.has s w Logic.x a -> compute (F.special F.ex) s pins=flag (B.special w a).
  Proof. apply B.exceptional. Qed.
  Lemma ey s w a : B.has s w Logic.y a -> compute (F.special F.ey) s pins=flag (B.special w a).
  Proof. apply B.exceptional. Qed.
  Lemma mux n (x y:signal n) b c s : compute b s pins=flag c ->
    compute (Mirror.mux b x y) s pins=if c then compute x s pins else compute y s pins.
  Proof. intro A. now rewrite Addresses.mux_run,A,truth_flag. Qed.
  Lemma branch s c b t f :
    compute c s pins=flag b -> value s (F.select c t f)=if b then value s t else value s f.
  Proof.
    intro A. unfold value. cbn [F.select fst snd]. rewrite !Addresses.mux_run,A,truth_flag.
    destruct b;reflexivity.
  Qed.
  Lemma key s k : compute (Logic.is F.fn k) s pins=flag (FloatIssue.fn (s Op) =? clip 4 k).
  Proof. reflexivity. Qed.
End FloatSpecial.
