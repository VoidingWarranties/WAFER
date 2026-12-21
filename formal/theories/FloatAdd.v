(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals Psatz.
From Flocq Require Import Core.Core IEEE754.Binary.
From WAFER Require Export AddControl AlignClock.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue NumericInstruction.
Module FloatAdd.
  Module L:=AddMagnitude.
  Module M:=AddSpec.
  Module I:=AddControl.
  Module R0:=FloatReal.
  Module D:=FloatStart.
  Module B:=FloatFields.
  Module P:=PackClock.
  Module S:=FloatSeed.
  Module C0:=AlignClock.
  Module V:=AlignBits.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Record operands s p w sign sub a b : Prop := {
    active:P.active s p w sign (S.mant w a) (S.power w a);
    second:s B=S.mant w b;
    exponent:s EB=Exponent.enc (S.power w b);
    operation:s Subtract=flag sub
  }.
  Lemma align s w sign sub a b y :
    operands s Align w sign sub a b ->
    R0.nonzero w a -> R0.nonzero w b -> W.mag w b<=W.mag w a ->
    PackReal.result w sign (V.eval sub (R0.mag w a) (R0.mag w b)) y ->
    calculated s 193 (W.raw w y) 0.
  Proof.
    intros [G B0 E0 T] H J X U0.
    destruct (L.order w a b H J X) as [K [M0 L0]].
    pose proof (S.bounds w a) as [Y0 Y1]. pose proof (S.bounds w b) as [Z0 Z1].
    refine (C0.loop 62 _ _ _ _ (S.mant w a) (S.power w a) (S.power w b)
      (R0.mag w b) _ _ _ U0);[|now rewrite B0].
    constructor;try assumption;rewrite ?B0;try assumption.
    - apply V.low,V.fresh_mant.
    - split;intros;[apply V.fresh_mant|apply V.low,V.fresh_mant].
    - lia.
    - intro Q. split;[auto|right;apply V.low,V.fresh_mant].
    - apply Sticky.exact.
    - exact (R0.positive _ _ J).
  Qed.
  Definition switch:=Logic.seqp [put A U.b;put B U.a;put EA U.eb;put EB U.ea;put Sign F.y_sign].
  Lemma order s change :
    running s Order -> compute F.larger_y s pins=flag change ->
    P.row s (both (if change then switch else skip) (Logic.ngoto Align)).
  Proof.
    intros G H r O X Y0. rewrite (Stages.once _ _ _ G O X Y0).
    change (Cycle.operation (number Order)) with U.order.
    unfold U.order,execute,Logic.when_. rewrite !Cycle.both_run,Cycle.if_run,H,truth_flag.
    destruct change;reflexivity.
  Qed.
  Lemma arrange s w sub a b :
    operands s Order w (W.sign w a) (L.minus w sub a b) a b ->
    B.has s w Logic.x a -> B.has s w Logic.y b -> FloatIssue.fn (s Op)=I.fn sub ->
    M.fast w sub a b=false ->
    calculated s 194 (W.raw w (M.output w sub a b)) 0.
  Proof.
    intros [G B0 E0 V0] X Y0 K H.
    pose proof (P.live _ _ _ _ _ _ G) as N0.
    pose proof (order _ _ N0 (FloatCompare.smaller _ _ _ _ X Y0)) as J.
    pose proof (I.sy _ _ _ _ Y0 K) as S0.
    pose proof (M.result _ _ _ _ H) as Z0.
    destruct (M.slow _ _ _ _ H) as [U0 [U1 _]].
    apply (NumericPath.extend _ 1 _ 193 _ _ (tick (fire _ _ N0))).
    unfold M.sgn,M.magnitude,L.swap,FloatOrder.smaller in Z0. unfold FloatOrder.smaller in J.
    destruct (N.ltb_spec (W.mag w a) (W.mag w b)) as [Y1|Y1].
    - refine (align _ _ _ _ _ _ _ _ U1 U0 ltac:(lia) Z0).
      constructor;[constructor| | |];
        [apply (proceed _ _ _ N0 ltac:(discriminate))| | | | | | | | | ];
        try (rewrite (frozen _ Op (fire _ _ N0) eq_refl);destruct G;assumption);
        P.field_clock J;destruct G;assumption.
    - refine (align _ _ _ _ _ _ _ _ U0 U1 Y1 Z0).
      constructor;[eapply P.advance;[exact G|discriminate| | | | |]| | |];
        P.field_clock J;destruct G;assumption.
  Qed.

  Lemma calculate w sub a b :
    verifies (I.op w sub) (two (W.val w a) (W.val w b)) 195 (ok (W.val w (M.output w sub a b))).
  Proof.
    intros s G O A0 Y0. destruct (I.controls w sub) as [P0 [T0 [I0 [U0 [Q [H [C1 [Z J0]]]]]]]].
    rewrite <-O in P0,T0,I0,U0,Q,H,C1,Z,J0.
    assert (J:B.has s w Logic.x a) by exact (conj I0 A0).
    assert (K:B.has s w Logic.y b) by exact (conj I0 Y0).
    pose proof (I.decision _ _ _ _ _ J K J0 T0) as E0.
    destruct (M.fast w sub a b) eqn:L0.
    - eapply NumericPath.relax;[exact (D.bypass _ _ _ _ G eq_refl P0 U0 C1 E0)|lia].
    - assert (V0:D.invalid s=false) by (unfold D.invalid;now rewrite U0).
      destruct (D.slow _ _ _ (conj G P0) C1 E0 V0) as [N J1]. rewrite Z in N.
      destruct (S.unary _ _ _ _ J1 J Q H) as [W0 M0 E1 F0 _].
      destruct (S.right _ _ _ _ J1 K) as [V1 V2].
      assert (OP:step s Op=s Op) by exact (frozen _ Op (or_introl G) eq_refl).
      apply (NumericPath.extend _ 1 _ 194 _ _ (tick (or_introl G))).
      refine (arrange _ _ _ _ _ _ _ _ _ L0).
      + constructor;[constructor| | |];try assumption;try (now rewrite OP).
        rewrite J1 by (try discriminate;reflexivity). exact (I.subtract _ _ _ _ _ J K J0).
      + split;[now rewrite OP|]. change (step s Data=W.raw w a).
        rewrite (frozen _ Data (or_introl G) eq_refl). exact A0.
      + split;[now rewrite OP|]. change (step s Y=W.raw w b).
        rewrite (frozen _ Y (or_introl G) eq_refl). exact Y0.
      + now rewrite OP.
  Qed.
  Theorem arithmetic w sub a b :
    refines (I.op w sub) (two (W.val w a) (W.val w b)) (BI_binop (W.ty w) (M.kind sub)) 195
      (ok (W.val w (M.output w sub a b))).
  Proof.
    apply lift;[destruct w,sub;reflexivity|destruct w,sub;reflexivity|
      apply rs_binop_success;apply M.semantic|apply calculate].
  Qed.
End FloatAdd.
