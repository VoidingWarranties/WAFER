(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals Psatz.
From Flocq Require Import Core.Core IEEE754.Binary.
From WAFER Require Export RootStart MulDivSpec.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue NumericInstruction.
Module FloatRoot.
  Module M:=MulDivSpec.
  Module R0:=FloatReal.
  Module V:=PackReal.
  Module S:=FloatSeed.
  Module B:=FloatFields.
  Module X:=FloatSpecial.
  Module D:=FloatStart.
  Module C0:=FloatCompare.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition nan_type w:=W.t w->{x:W.t w| W.nan w x=true}.
  Definition nan w:nan_type w:=match w as u return nan_type u with
    true=>fun z=>exist _ (Wasm_float.Float64.nans [z]) (Wasm_float.Float64.nans_is_nan [z])
   |false=>fun z=>exist _ (Wasm_float.Float32.nans [z]) (Wasm_float.Float32.nans_is_nan [z]) end.
  Definition operation w:=Bsqrt _ _ (R0.greater w) (R0.room w) (nan w) R0.nearest.
  Definition invalid w a:=W.nan w a || (W.sign w a && negb (B.zero w a)).
  Definition bypass w a:=B.special w a || B.zero w a.
  Definition fast w a:=invalid w a || bypass w a.
  Definition output w a:=if invalid w a then W.qnan w else
    if bypass w a then a else operation w a.
  Lemma semantic w a :
    app_unop (Unop_f UOF_sqrt) (W.val w a)=W.val w (output w a).
  Proof.
    destruct w;destruct a as [s|s|s p P|s m e H];destruct s;try reflexivity.
  Qed.
  Lemma slow w a : fast w a=false ->
    R0.nonzero w a /\ W.sign w a=false /\ output w a=operation w a.
  Proof.
    unfold fast. rewrite orb_false_iff. intros [H J]. unfold output. rewrite H,J.
    unfold bypass in J. rewrite orb_false_iff in J. unfold invalid in H.
    destruct J as [D0 G]. rewrite G in H. cbn [negb] in H. rewrite andb_true_r,orb_false_iff in H.
    unfold R0.nonzero. rewrite R0.finite,D0,G. tauto.
  Qed.
  Lemma result w a : fast w a=false ->
    V.result w false (sqrt (R0.mag w a)) (output w a).
  Proof.
    intro H. destruct (slow _ _ H) as [J [Z ->]].
    pose proof (Bsqrt_correct _ _ (R0.greater w) (R0.room w) (nan w) R0.nearest a) as [X0 [D0 K]].
    assert (P0:V.finite w (operation w a)=true).
    { unfold operation,V.finite. rewrite D0. destruct a as [b|b|b p P|b m e P];
        destruct b;destruct J;try discriminate;reflexivity. }
    assert (Y0:W.sign w (operation w a)=false).
    { rewrite <-Z. apply K. change (W.nan w (operation w a)=false). destruct (operation w a);try discriminate;reflexivity. }
    change (V.num w (operation w a)=Nearest.quantize w (sqrt (V.num w a))) in X0.
    rewrite (R0.original w a (proj1 J)),Z in X0. unfold R0.signed in X0.
    rewrite <-(Rabs_pos_eq _ (sqrt_pos (R0.mag w a))).
    apply R0.relation. unfold R0.ok. rewrite <-X0.
    rewrite Rlt_bool_true by apply abs_B2R_lt_emax. auto.
  Qed.
  Definition op w:=FloatSign.opcode w 6.
  Lemma controls w :
    let k:=op w in floating k=true /\ dst k=w /\ src k=w /\
    to_int k=false /\ from_int k=false /\ S.mul_sign k=false /\
    choice k=F.root /\ D.route k=Unpack /\ FloatIssue.fn k=6.
  Proof. destruct w;repeat split;reflexivity. Qed.
  Lemma decision s w a :
    B.has s w Logic.x a -> dst (s Op)=w ->
    value s F.root=(fast w a,if fast w a then W.raw w (output w a) else compute F.qnan s pins).
  Proof.
    intros H D0.
    assert (J:compute (bor F.nx (band F.sx (inv F.zx))) s pins=flag (invalid w a)).
    { rewrite Choice.either8,C0.and1,C0.not1,(X.nx _ _ _ H),(X.sx _ _ _ H),(X.zx _ _ _ H).
      C0.flags. reflexivity. }
    assert (K:compute (bor (F.special F.ex) F.zx) s pins=flag (bypass w a)).
    { rewrite Choice.either8,(X.ex _ _ _ H),(X.zx _ _ _ H),Addresses.or_flag. reflexivity. }
    unfold F.root,F.first. cbn [List.fold_right fst snd].
    rewrite (X.branch _ _ _ _ _ J),(X.branch _ _ _ _ _ K). unfold fast,output.
    destruct (invalid w a);[exact (f_equal (pair true) (X.qnan _ _ D0))|].
    destruct (bypass w a);[exact (f_equal (pair true) (FloatSign.x _ _ _ (proj1 H) (proj2 H)))|reflexivity].
  Qed.

  Lemma calculate w a :
    verifies (op w) (one (W.val w a)) 128 (ok (W.val w (output w a))).
  Proof.
    intros s G O A0 Y0. destruct (controls w) as [P0 [T0 [I0 [U0 [Q [H [C1 [Z J0]]]]]]]].
    rewrite <-O in P0,T0,I0,U0,Q,H,C1,Z,J0.
    assert (J:B.has s w Logic.x a) by exact (conj I0 A0).
    assert (K:B.has s w Logic.y a) by exact (conj I0 Y0).
    pose proof (decision _ _ _ J T0) as E0.
    destruct (fast w a) eqn:L.
    - eapply NumericPath.relax;[exact (D.bypass _ _ _ _ G eq_refl P0 U0 C1 E0)|lia].
    - assert (V0:D.invalid s=false) by (unfold D.invalid;now rewrite U0).
      destruct (D.slow _ _ _ (conj G P0) C1 E0 V0) as [N J1]. rewrite Z in N.
      destruct (S.unary _ _ _ _ J1 J Q H) as [W0 M0 E1 F0 _].
      destruct (S.right _ _ _ _ J1 K) as [V1 _].
      assert (OP:step s Op=s Op) by exact (frozen _ Op (or_introl G) eq_refl).
      destruct (slow _ _ L) as [X0 [Y1 _]]. rewrite Y1 in W0.
      apply (NumericPath.extend _ 1 _ 127 _ _ (tick (or_introl G))).
      refine (RootStart.prepare _ _ _ _ _ _ _ _ _ _ (result _ _ L)).
      + constructor;try assumption;now rewrite OP.
      + now rewrite OP.
      + split;[exact (R0.large _ _ X0)|apply S.bounds].
      + rewrite V1. apply S.bounds.
      + split;[unfold S.power,PackClock.minimum;lia|apply S.bounds].
  Qed.
  Theorem root w a :
    refines (op w) (one (W.val w a)) (BI_unop (W.ty w) (Unop_f UOF_sqrt)) 128
      (ok (W.val w (output w a))).
  Proof.
    apply lift;[destruct w;reflexivity|destruct w;reflexivity|
      rewrite <-semantic;apply rs_unop|apply calculate].
  Qed.
End FloatRoot.
