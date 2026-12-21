(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals Psatz.
From Flocq Require Import Core.Core IEEE754.Binary.
From WAFER Require Export DivSpec FloatReal IntRange.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue NumericInstruction.
Module FromInteger.
  Module I:=WasmWord.
  Module P:=PackClock.
  Module R0:=FloatReal.
  Module D:=DivPath.
  Module V:=PackReal.
  Module T:=Sticky.
  Module S:=FloatSeed.
  Module F0:=FloatStart.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition op (u w:bool) (unsigned:bool):=
    (if w then 183 else 178)+(if u then 2 else 0)+flag unsigned.
  Definition number_z u (sg:bool) x:=if sg then I.signed u x else Z.of_N x.
  Definition inst u w v:=BI_cvtop (W.ty w) CVO_convert (I.ty u) (IntRange.code v).
  Definition output u w v a:=R0.ofZ w (number_z u (negb v) (I.raw u a)).
  Lemma reduces u w v a :
    reduce_simple (NumericInstruction.code (one (I.val u a)) (inst u w v))
      (out (ok (W.val w (output u w v a)))).
  Proof.
    apply rs_convert_success;[destruct u;reflexivity|].
    unfold output,number_z.
    destruct u,v;cbn [negb];rewrite ?I.signed32,?I.signed64,?I.raw32,?I.raw64;destruct w;reflexivity.
  Qed.
  Lemma controls u w v :
    let k:=op u w v in
    floating k=true /\ dst k=w /\ integer k=u /\ unsigned k=v /\
    to_int k=false /\ from_int k=true /\
    choice k=F.delayed /\ F0.route k=IntegerMag.
  Proof. destruct u,w,v;repeat split;reflexivity. Qed.
  Lemma math u w sg x :
    x<I.modulus u ->
    V.result w (DivControl.neg u sg x) (T.real (D.magnitude u sg x) 62)
      (R0.ofZ w (number_z u sg x)).
  Proof.
    intro H. pose proof (R0.integer w (number_z u sg x)) as K.
    assert (E0:number_z u sg x=D.signed (DivControl.neg u sg x) (D.magnitude u sg x)).
    { destruct sg;[now apply DivSpec.magnitude|reflexivity]. }
    assert (U:(number_z u sg x <? 0)%Z=DivControl.neg u sg x).
    { unfold number_z,DivControl.neg. rewrite I.signed_spec.
      destruct sg,(I.negative u x);cbn [andb];first [apply Z.ltb_lt|apply Z.ltb_ge];lia. }
    rewrite U in K.
    replace (T.real (D.magnitude u sg x) 62) with (Rabs (IZR (number_z u sg x)));[assumption|].
    rewrite E0. set (z:=D.magnitude u sg x).
    change (Rabs (IZR (D.signed (DivControl.neg u sg x) z))=IZR (Z.of_N z)*1)%R.
    rewrite Rmult_1_r. unfold D.signed. destruct (DivControl.neg u sg x);
      try rewrite opp_IZR,Rabs_Ropp;apply Rabs_pos_eq,IZR_le;lia.
  Qed.
  Lemma prepare s u v x : backed s ->
    from_int (s Op)=true -> integer (s Op)=u -> unsigned (s Op)=v ->
    s Data=x -> x<I.modulus u ->
    compute F.mant_x s pins=x /\ compute F.exp_x s pins=Exponent.enc 62 /\
    compute F.negative s pins=flag (DivControl.neg u (negb v) x).
  Proof.
    intros B0 H D0 V0 <- L. unfold F.mant_x,F.exp_x.
    rewrite !Addresses.mux_run,S.sign.
    change (truth (compute F.from_integer s pins)) with (from_int (s Op)).
    rewrite H,masked.
    change (truth (compute F.word64 s pins)) with (integer (s Op)).
    change (compute Logic.x s pins) with (s Data). rewrite D0,(I.select _ _ L).
    split;[reflexivity|]. split;[reflexivity|].
    change (N.land (1-compute F.unsigned s pins) (compute (Logic.signbit F.word64 Logic.x) s pins)=
      flag (DivControl.neg u (negb v) (s Data))).
    rewrite signbit. change (truth (compute F.word64 s pins)) with (integer (s Op)).
    change (compute Logic.x s pins) with (s Data).
    rewrite D0,(I.sign _ _ L),(bool_signal F.unsigned s B0).
    change (truth (compute F.unsigned s pins)) with (unsigned (s Op)).
    rewrite V0. replace (1-flag v) with (flag (negb v)) by (destruct v;reflexivity).
    now rewrite Addresses.and_flag.
  Qed.

  Lemma absolute s u w sg x :
    P.active s IntegerMag w (DivControl.neg u sg x) x 62 -> integer (s Op)=u ->
    x<I.modulus u ->
    P.active (step s) Normal w (DivControl.neg u sg x) (D.magnitude u sg x) 62.
  Proof.
    intros G Q L. pose proof (P.live _ _ _ _ _ _ G) as V0.
    assert (J:P.row s (both
         (if DivControl.neg u sg x then put A (Logic.choose64 F.word64 U.sum) else skip)
         (Logic.ngoto Normal))).
    { intros r O X Y0. rewrite (Stages.once _ _ r V0 O X Y0).
      change (Cycle.operation (number IntegerMag)) with
        (both (Logic.when_ U.sign (put A (Logic.choose64 F.word64 U.sum))) (Logic.ngoto Normal)).
      unfold execute,Logic.when_. rewrite !Cycle.both_run,Cycle.if_run.
      change (compute U.sign s pins) with (s Sign).
      rewrite (P.sign _ _ _ _ _ _ G),truth_flag.
      destruct (DivControl.neg u sg x);reflexivity. }
    eapply P.advance;[exact G|discriminate| | | | |];P.field_clock J;
      destruct G as [K H D0 S0 F1 M E0];destruct (DivControl.neg u sg x) eqn:N0;try assumption.
    - change (compute (Logic.choose64 F.word64 U.sum) s pins=D.magnitude u sg x).
      rewrite masked,Carry.sum,(Carry.neg _ _ K ltac:(tauto)).
      change (select (integer (s Op)) (Carry.word 0 (s A) true)=D.magnitude u sg x).
      rewrite Q,M. exact (D.absolute _ _ _ L N0).
    - unfold D.magnitude. rewrite N0. exact M.
  Qed.
  Lemma calculate u w v a :
    verifies (op u w v) (one (I.val u a)) 131 (ok (W.val w (output u w v a))).
  Proof.
    intros s G O A0 Y0. destruct (controls u w v) as [P0 [D0 [I0 [U0 [Q [H [C0 Z]]]]]]].
    rewrite <-O in P0,D0,I0,U0,Q,H,C0,Z.
    assert (V0:value s F.delayed=(false,compute F.qnan s pins)) by reflexivity.
    assert (B0:F0.invalid s=false) by (unfold F0.invalid;now rewrite Q).
    destruct (F0.slow _ _ _ (conj G P0) C0 V0 B0) as [K J]. rewrite Z in K.
    pose proof (I.bound u a) as L.
    assert (M:s Data=I.raw u a) by exact A0.
    destruct (prepare _ _ _ _ (proj1 (proj1 G)) H I0 U0 M L) as [R [E0 S0]].
    assert (OP:step s Op=s Op) by exact (frozen _ Op (or_introl G) eq_refl).
    assert (T0:P.active (step s) IntegerMag w (DivControl.neg u (negb v) (I.raw u a)) (I.raw u a) 62).
    { constructor;try assumption;try (rewrite OP;assumption);
       rewrite J by (try discriminate;reflexivity);try reflexivity;assumption. }
    rewrite <-OP in I0. pose proof (absolute _ _ _ _ _ T0 I0 L) as D1.
    apply (NumericPath.extend _ 1 _ 130 _ _ (tick (or_introl G))).
    apply (NumericPath.extend _ 1 _ 129 _ _ (tick (fire _ _ K))).
    exact (Normalize.exact _ _ _ _ _ _ D1 ltac:(lia) (math u w (negb v) (I.raw u a) L)).
  Qed.
  Theorem conversion u w v a :
    refines (op u w v) (one (I.val u a)) (inst u w v) 131 (ok (W.val w (output u w v a))).
  Proof.
    apply lift;[destruct u,w,v;reflexivity|destruct u,w,v;reflexivity|apply reduces|apply calculate].
  Qed.
End FromInteger.
