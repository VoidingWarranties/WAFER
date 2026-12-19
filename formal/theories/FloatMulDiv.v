(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals Psatz.
From Flocq Require Import Core.Core IEEE754.Binary.
From Sable Require Export ProductClock QuotientClock MulDivSpec.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue NumericInstruction.
Module FloatMulDiv.
  Module R0:=FloatReal.
  Module M:=MulDivSpec.
  Module L:=UnpackPair.
  Module B:=FloatFields.
  Module S:=FloatSeed.
  Module X:=FloatSpecial.
  Module D:=FloatStart.
  Module P:=PackClock.
  Module T:=Sticky.
  Module V:=FloatCompare.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition op w mul:=FloatSign.opcode w (L.fn mul).
  Lemma controls w mul :
    let k:=op w mul in floating k=true /\ dst k=w /\ src k=w /\
    to_int k=false /\ from_int k=false /\ S.mul_sign k=true /\
    choice k=F.mul_div /\ D.route k=Unpack /\ FloatIssue.fn k=L.fn mul.
  Proof. destruct w,mul;repeat split;reflexivity. Qed.

  Definition test:=Logic.is F.fn 9.
  Definition invalid:=bor F.unordered (mux test
    (bor (band (F.special F.ex) F.zy) (band (F.special F.ey) F.zx))
    (bor (band F.zx F.zy) (band (F.special F.ex) (F.special F.ey)))).
  Definition inf:=bor (F.special F.ex) (mux test (F.special F.ey) F.zy).
  Definition zero:=bor F.zx (mux test F.zy (F.special F.ey)).
  Section Classify.
    Context (s:file) (w mul:bool) (a b:W.t w)
      (H:B.has s w Logic.x a) (J:B.has s w Logic.y b)
      (K:FloatIssue.fn (s Op)=L.fn mul) (W0:dst (s Op)=w).
    Lemma key : compute test s pins=flag mul.
    Proof. unfold test. rewrite X.key,K. destruct mul;reflexivity. Qed.
    Lemma sign : compute F.product_sign s pins=flag (M.sign w a b).
    Proof. unfold F.product_sign. rewrite V.xor1,(X.sx _ _ _ H),(X.sy _ _ _ J),V.xor. reflexivity. Qed.
    Ltac atoms := rewrite ?(X.ex _ _ _ H),?(X.ey _ _ _ J),?(X.zx _ _ _ H),?(X.zy _ _ _ J);
      V.flags;destruct mul;cbn beta iota;V.flags;reflexivity.
    Lemma bad : compute invalid s pins=flag (M.bad w mul a b).
    Proof.
      unfold invalid. rewrite Choice.either8,(V.unordered _ _ _ _ H J),(X.mux _ _ _ _ _ _ key).
      rewrite !Choice.either8,!V.and1. atoms.
    Qed.
    Lemma infinite : compute inf s pins=flag (M.inf w mul a b).
    Proof. unfold inf. rewrite Choice.either8,(X.mux _ _ _ _ _ _ key). atoms. Qed.
    Lemma zeros : compute zero s pins=flag (M.zero w mul a b).
    Proof. unfold zero. rewrite Choice.either8,(X.mux _ _ _ _ _ _ key). atoms. Qed.
    Lemma decision : value s F.mul_div=(M.fast w mul a b,
      if M.fast w mul a b then W.raw w (M.output w mul a b) else compute F.qnan s pins).
    Proof.
      unfold F.mul_div,F.first. cbn [List.fold_right fst snd].
      fold test. fold invalid. fold inf. fold zero.
      rewrite (X.branch _ _ _ _ _ bad),(X.branch _ _ _ _ _ infinite),(X.branch _ _ _ _ _ zeros).
      unfold M.fast,M.output. destruct (M.bad w mul a b).
      - exact (f_equal (pair true) (X.qnan _ _ W0)).
      - destruct (M.inf w mul a b).
        + exact (f_equal (pair true) (X.infinity _ _ _ _ W0 sign)).
        + destruct (M.zero w mul a b);[exact (f_equal (pair true) (X.zero _ _ _ _ W0 sign))|reflexivity].
    Qed.
  End Classify.

  Lemma iterate s w b mul i j :
    L.initial s w b mul (L.combination mul i j) -> Unpack.top (s A) -> Unpack.top (s B) ->
    exists t u, moves s 63 t /\ P.active t Normal w b u (L.combination mul i j) /\
      2^61<=u /\ T.models 2 u (L.combination mul i j) (M.eval mul (T.real (s A) i) (T.real (s B) j)).
  Proof.
    destruct mul;[exact (ProductClock.product_loop _ _ _ _ _)|exact (QuotientClock.divide _ _ _ _ _)].
  Qed.
  Lemma compute_pair s w b mul k d y :
    L.pair s w b mul k d -> 0 < s A<2^63 -> 0 < s B<2^63 ->
    (-1022<=k<=1024)%Z -> (-1022<=d<=1024)%Z ->
    PackReal.result w b (M.eval mul (T.real (s A) k) (T.real (s B) d)) y ->
    calculated s 256 (W.raw w y) 0.
  Proof.
    intros G J Q F0 F1 R.
    destruct (L.prepare _ _ _ _ _ _ G J Q F0 F1)
      as [n [t [u [V0 [N0 [K [P0 [A0 [B0 [i [j [-> [X0 Y0]]]]]]]]]]]]].
    destruct (iterate _ _ _ _ i j P0 A0 B0) as [v [a [O [D0 [T0 W0]]]]].
    rewrite X0,Y0 in W0.
    eapply NumericPath.relax.
    - exact (NumericPath.extend _ _ _ _ _ _ (then_ N0 O)
        (Normalize.approx _ _ _ _ _ _ _ D0 ltac:(lia) T0 W0 R)).
    - lia.
  Qed.
  Lemma calculate w mul a b :
    verifies (op w mul) (two (W.val w a) (W.val w b)) 257 (ok (W.val w (M.output w mul a b))).
  Proof.
    intros s G O A0 Y0. destruct (controls w mul) as [P0 [T0 [I0 [U0 [Q [H [C0 [Z J0]]]]]]]].
    rewrite <-O in P0,T0,I0,U0,Q,H,C0,Z,J0.
    assert (J:B.has s w Logic.x a) by exact (conj I0 A0).
    assert (K:B.has s w Logic.y b) by exact (conj I0 Y0).
    pose proof (decision _ _ _ _ _ J K J0 T0) as E0.
    destruct (M.fast w mul a b) eqn:L0.
    - eapply NumericPath.relax;[exact (D.bypass _ _ _ _ G eq_refl P0 U0 C0 E0)|lia].
    - assert (V0:D.invalid s=false) by (unfold D.invalid;now rewrite U0).
      destruct (D.slow _ _ _ (conj G P0) C0 E0 V0) as [W0 J1]. rewrite Z in W0.
      assert (OP:step s Op=s Op) by exact (frozen _ Op (or_introl G) eq_refl).
      destruct (S.left _ _ _ J Q) as [MX EX]. destruct (S.right _ _ _ _ J1 K) as [MY EY].
      assert (A1:step s A=S.mant w a)
        by (rewrite J1 by (try discriminate;reflexivity);exact MX).
      assert (F1:step s Sign=flag (M.sign w a b)).
      { rewrite J1 by (try discriminate;reflexivity).
        change (compute F.negative s pins=flag (M.sign w a b)).
        rewrite S.sign,Q,H. exact (sign _ _ _ _ J K). }
      destruct (M.slow _ _ _ _ L0) as [X0 [Y1 _]].
      pose proof (M.result _ _ _ _ L0) as R1.
      unfold R0.mag in R1. rewrite <-A1,<-MY in R1.
      apply (NumericPath.extend _ 1 _ 256 _ _ (tick (or_introl G))).
      refine (compute_pair _ _ _ _ _ _ _ _ _ _ _ _ R1).
      + split;[constructor|split;[exact EY|split]];try assumption;try reflexivity;
          try (rewrite OP;assumption);rewrite J1 by (try discriminate;reflexivity);try reflexivity;exact EX.
      + rewrite A1. split;[exact (R0.large _ _ X0)|apply S.bounds].
      + rewrite MY. split;[exact (R0.large _ _ Y1)|apply S.bounds].
      + apply S.bounds.
      + apply S.bounds.
  Qed.
  Theorem arithmetic w mul a b :
    refines (op w mul) (two (W.val w a) (W.val w b)) (BI_binop (W.ty w) (M.kind mul)) 257
      (ok (W.val w (M.output w mul a b))).
  Proof.
    apply lift;[destruct w,mul;reflexivity|destruct w,mul;reflexivity|
      apply rs_binop_success;apply M.semantic|apply calculate].
  Qed.
End FloatMulDiv.
