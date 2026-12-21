(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export FloatOrder.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue NumericInstruction.
Module FloatCompare.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module B:=FloatFields.
  Module O:=FloatOrder.
  Lemma and1 x y s : compute (@band 1 x y) s pins=N.land (compute x s pins) (compute y s pins).
  Proof. reflexivity. Qed.
  Lemma xor1 x y s : compute (@bxor 1 x y) s pins=N.lxor (compute x s pins) (compute y s pins).
  Proof. reflexivity. Qed.
  Lemma not1 x s : compute (@inv 1 x) s pins=1-compute x s pins.
  Proof. reflexivity. Qed.
  Lemma eq n (x y:signal n) s :
    compute (eqs x y) s pins=flag (compute x s pins =? compute y s pins).
  Proof. reflexivity. Qed.
  Lemma ne n (x y:signal n) s :
    compute (nes x y) s pins=flag (negb (compute x s pins =? compute y s pins)).
  Proof. reflexivity. Qed.
  Lemma flip b : 1-flag b=flag (negb b).
  Proof. destruct b;reflexivity. Qed.
  Lemma xor b c : N.lxor (flag b) (flag c)=flag (xorb b c).
  Proof. destruct b,c;reflexivity. Qed.
  Ltac logic :=
    repeat first [rewrite and1|rewrite Choice.either8|rewrite xor1|rewrite not1|rewrite eq|
      rewrite ne|rewrite Addresses.mux_run|rewrite Addresses.is_flag].
  Ltac flags :=
    repeat first [rewrite Addresses.and_flag|rewrite Addresses.or_flag|rewrite xor|
      rewrite flip|rewrite truth_flag].
  Section Decode.
    Context (s:file) (w:bool) (a b:W.t w)
      (X:B.has s w Logic.x a) (Y0:B.has s w Logic.y b).
    Lemma unordered : compute F.unordered s pins=flag (O.unordered w a b).
    Proof.
      unfold F.unordered,F.nx,F.ny,F.ex,F.ey,F.fx,F.fy.
      rewrite Choice.either8,(B.isnan _ _ _ _ X),(B.isnan _ _ _ _ Y0).
      apply Addresses.or_flag.
    Qed.
    Lemma zeros : compute (band F.zx F.zy) s pins=flag (O.zeros w a b).
    Proof.
      unfold F.zx,F.zy,F.mx,F.my.
      rewrite and1,(B.iszero _ _ _ _ X),(B.iszero _ _ _ _ Y0).
      apply Addresses.and_flag.
    Qed.
    Lemma equal : compute F.equal s pins=flag (O.equal w a b).
    Proof.
      unfold F.equal,F.sx,F.sy,F.mx,F.my.
      rewrite Choice.either8,zeros,and1,!eq,(B.sign _ _ _ _ X),(B.sign _ _ _ _ Y0),
        (B.mag _ _ _ _ X),(B.mag _ _ _ _ Y0). flags. reflexivity.
    Qed.
    Lemma smaller : compute F.larger_y s pins=flag (O.smaller w a b).
    Proof.
      change (flag (compute (F.mag Logic.x) s pins <? compute (F.mag Logic.y) s pins)=flag (O.smaller w a b)).
      now rewrite (B.mag _ _ _ _ X),(B.mag _ _ _ _ Y0).
    Qed.
    Lemma less : compute F.less s pins=flag (O.less w a b).
    Proof.
      unfold F.less,F.sx,F.sy. logic.
      rewrite equal,smaller,(B.sign _ _ _ _ X),(B.sign _ _ _ _ Y0). flags.
      unfold O.less,O.same_sign.
      destruct (negb (flag (W.sign w a) =? flag (W.sign w b)));rewrite Addresses.and_flag;reflexivity.
    Qed.
  End Decode.

  Lemma predicate s w a b r :
    B.has s w Logic.x a -> B.has s w Logic.y b -> FloatIssue.fn (s Op)=O.key r ->
    compute F.predicate s pins=flag (app_relop (Relop_f r) (W.val w a) (W.val w b)).
  Proof.
    intros X Y0 R. rewrite O.decoded,O.flags. unfold F.predicate,Logic.cases.
    cbn [List.fold_right fst snd]. logic.
    change (compute F.fn s pins) with (FloatIssue.fn (s Op)).
    rewrite R,(unordered _ _ _ _ X Y0),(less _ _ _ _ X Y0),(equal _ _ _ _ X Y0). flags.
    destruct (O.unordered w a b),r;reflexivity.
  Qed.
  Definition op (w:bool) r:=(if w then 97 else 91)+O.key r.
  Theorem relation w r a b :
    refines (op w r) (two (W.val w a) (W.val w b))
      (BI_relop (W.ty w) (Relop_f r)) 2
      (ok (VAL_int32 (wasm_bool (app_relop (Relop_f r) (W.val w a) (W.val w b))))).
  Proof.
    apply lift;[destruct w,r;reflexivity|destruct w,r;reflexivity|apply rs_relop|].
    apply (FloatStart.direct _ _ _ (Logic.pad 63 F.predicate));
      [destruct w,r;reflexivity|destruct w,r;reflexivity|destruct w,r;reflexivity|].
    intros s H D V. rewrite WasmWord.boolean.
    assert (P:src (s Op)=w) by (rewrite H;destruct w,r;reflexivity).
    exact (predicate s w a b r (conj P D) (conj P V) ltac:(rewrite H;destruct w,r;reflexivity)).
  Qed.
End FloatCompare.
