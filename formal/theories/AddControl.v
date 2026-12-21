(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia.
From WAFER Require Export AddSpec.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue.
Module AddControl.
  Module X:=FloatSpecial.
  Module B:=FloatFields.
  Module C0:=FloatCompare.
  Module L:=AddMagnitude.
  Module M:=AddSpec.
  Module D:=FloatStart.
  Local Open Scope N_scope.
  Definition fn (sub:bool):=if sub then 8 else 7.
  Definition op w sub:=FloatSign.opcode w (fn sub).
  Lemma controls w sub :
    let k:=op w sub in floating k=true /\ dst k=w /\ src k=w /\
    to_int k=false /\ from_int k=false /\ FloatSeed.mul_sign k=false /\
    choice k=F.addition /\ D.route k=Order /\ FloatIssue.fn k=fn sub.
  Proof. destruct w,sub;repeat split;reflexivity. Qed.
  Definition invalid:=bor F.unordered
    (band (band (F.special F.ex) (F.special F.ey)) (nes F.sx F.y_sign)).
  Definition cancel:=band (eqs F.mx F.my) (nes F.sx F.y_sign).
  Definition neg:=bxor F.raw_y (mux (Logic.is F.fn 8) F.mask (lit 64 0)).
  Section Issue.
    Context (s:file) (w sub:bool) (a b:W.t w)
      (H:B.has s w Logic.x a) (J:B.has s w Logic.y b)
      (K:FloatIssue.fn (s Op)=fn sub) (W0:dst (s Op)=w).
    Lemma key : compute (Logic.is F.fn 8) s pins=flag sub.
    Proof. rewrite X.key,K. destruct sub;reflexivity. Qed.
    Lemma sy : compute F.y_sign s pins=flag (L.sign sub (W.sign w b)).
    Proof.
      unfold F.y_sign. rewrite C0.xor1,(X.sy _ _ _ J),key,C0.xor.
      destruct sub,(W.sign w b);reflexivity.
    Qed.
    Lemma subtract : compute F.sub s pins=flag (L.minus w sub a b).
    Proof.
      unfold F.sub. rewrite C0.xor1,(X.sx _ _ _ H),sy,C0.xor. reflexivity.
    Qed.
    Lemma ne : compute (nes F.sx F.y_sign) s pins=flag (L.minus w sub a b).
    Proof.
      rewrite C0.ne,(X.sx _ _ _ H),sy. unfold L.minus.
      destruct (W.sign w a),(L.sign sub (W.sign w b));reflexivity.
    Qed.
    Lemma bad : compute invalid s pins=flag (M.invalid w sub a b).
    Proof.
      unfold invalid. rewrite Choice.either8,(C0.unordered _ _ _ _ H J),!C0.and1,ne,
        (X.ex _ _ _ H),(X.ey _ _ _ J). C0.flags. reflexivity.
    Qed.
    Lemma opposite : compute cancel s pins=flag (L.cancel w sub a b).
    Proof.
      unfold cancel,F.mx,F.my. rewrite C0.and1,C0.eq,ne,(B.mag _ _ _ _ H),(B.mag _ _ _ _ J),
        Addresses.and_flag. reflexivity.
    Qed.
    Lemma with_sign : compute neg s pins=W.raw w (W.signed w (L.sign sub (W.sign w b)) b).
    Proof.
      change (N.lxor (compute F.raw_y s pins)
          (if truth (compute (Logic.is F.fn 8) s pins) then compute F.mask s pins else 0)=
          W.raw w (W.signed w (L.sign sub (W.sign w b)) b)).
      rewrite key,truth_flag,(FloatSign.y _ _ _ (proj1 J) (proj2 J)),FloatSign.mask,(proj1 J).
      destruct sub;[apply W.toggle|]. rewrite N.lxor_0_r. destruct b;reflexivity.
    Qed.
    Lemma decision : value s F.addition=(M.fast w sub a b,
      if M.fast w sub a b then W.raw w (M.output w sub a b) else compute F.qnan s pins).
    Proof.
      unfold F.addition,F.first. cbn [List.fold_right fst snd]. fold invalid. fold cancel. fold neg.
      rewrite (X.branch _ _ _ _ _ bad),
        (X.branch _ _ _ _ _ (X.ex _ _ _ H)),(X.branch _ _ _ _ _ (X.ey _ _ _ J)),
        (X.branch _ _ _ _ _ (C0.zeros _ _ _ _ H J)),
        (X.branch _ _ _ _ _ (X.zx _ _ _ H)),(X.branch _ _ _ _ _ (X.zy _ _ _ J)),
        (X.branch _ _ _ _ _ opposite).
      unfold M.fast,M.output.
      destruct (M.invalid w sub a b);[exact (f_equal (pair true) (X.qnan _ _ W0))|].
      destruct (B.special w a);[exact (f_equal (pair true) (X.infinity _ _ _ _ W0 (X.sx _ _ _ H)))|].
      destruct (B.special w b);[exact (f_equal (pair true) (X.infinity _ _ _ _ W0 sy))|].
      destruct (FloatOrder.zeros w a b).
      - assert (E0:compute (band F.sx F.y_sign) s pins=flag (W.sign w a && L.sign sub (W.sign w b)))
          by (rewrite C0.and1,(X.sx _ _ _ H),sy;apply Addresses.and_flag).
        exact (f_equal (pair true) (X.zero _ _ _ _ W0 E0)).
      - destruct (B.zero w a);[exact (f_equal (pair true) with_sign)|].
        destruct (B.zero w b);[exact (f_equal (pair true) (FloatSign.x _ _ _ (proj1 H) (proj2 H)))|].
        destruct (L.cancel w sub a b);[destruct w;reflexivity|reflexivity].
    Qed.
  End Issue.
End AddControl.
