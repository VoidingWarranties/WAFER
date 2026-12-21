(* SPDX-License-Identifier: Apache-2.0 *)
(* Limit and sign restore. The signed minimum, unlike its positive
   counterpart, is allowed. An unsigned zero can carry either sign. *)
From WAFER Require Export IntRange.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue NumericInstruction.
Module IntLimit.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module R:=IntRange.
  Module I:=WasmWord.
  Module T:=Truncate.
  Definition high w x := negb w && negb (field 32 32 x =? 0).
  Definition overflow w b x :=
    truth (NumWords.sign w x) && (negb b || negb (x mod I.half w =? 0)).
  Definition rejected w u b x:=
    high w x || (if u:bool then b && negb (x =? 0) else overflow w b x).
  Lemma wide w x : x<2^64 -> (high w x=false <-> x<I.modulus w).
  Proof.
    intro X. destruct w;[split;auto|].
    change (negb (x/2^32 mod 2^32 =? 0)=false <-> x<2^32).
    rewrite N.mod_small by (apply N.Div0.div_lt_upper_bound;exact X).
    rewrite negb_false_iff,N.eqb_eq.
    split;[intro H|apply N.div_small].
    pose proof (N.div_mod x (2^32) ltac:(lia)).
    pose proof (N.mod_lt x (2^32) ltac:(lia)). lia.
  Qed.
  Lemma signed w b x :
    x<I.modulus w -> overflow w b x=
      (if b then I.half w <? x else I.half w <=? x).
  Proof.
    intro X. unfold overflow. rewrite I.sign by exact X. rewrite truth_flag.
    unfold I.negative. rewrite I.twice in X.
    destruct (N.leb_spec (I.half w) x) as [H|H].
    - replace (x mod I.half w) with (x-I.half w) by (apply N.mod_unique with 1;lia).
      destruct b,(N.ltb_spec (I.half w) x),(N.eqb_spec (x-I.half w) 0);try reflexivity;lia.
    - destruct b,(N.ltb_spec (I.half w) x);try reflexivity;lia.
  Qed.
  Theorem correct w u b x : x<2^64 ->
    rejected w u b x=negb (R.fits w u (T.signed b (Z.of_N x))).
  Proof.
    intro X. unfold rejected. destruct (high w x) eqn:H.
    - destruct (R.fits _ _ _) eqn:E;[|reflexivity]. apply R.small in E.
      rewrite (proj2 (wide _ _ X) E) in H. discriminate.
    - apply (wide _ _ X) in H. rewrite (signed _ _ _ H). cbn [orb].
      apply Bool.eq_true_iff_eq. rewrite negb_true_iff.
      rewrite <-Bool.not_true_iff_false,R.range. rewrite I.twice in H.
      destruct u,b;cbv [R.lower R.upper T.signed SpecFloat.cond_Zopp negb andb];
        rewrite ?I.twice;destruct (N.eqb_spec x 0),(N.ltb_spec (I.half w) x),
          (N.leb_spec (I.half w) x);intuition lia.
  Qed.

  Definition invalid:=bor (band (inv F.word64) (Logic.nonzero (cut 32 32 U.a)))
      (Mirror.mux F.unsigned (band U.sign (Logic.nonzero U.a)) U.signed_overflow).
  Lemma test s w u b : backed s -> integer (s Op)=w -> unsigned (s Op)=u ->
    s Sign=flag b -> compute invalid s pins=flag (rejected w u b (s A)).
  Proof.
    intros O <- <- S.
    assert (Q:compute U.signed_overflow s pins=flag (overflow (integer (s Op)) b (s A))).
    { unfold U.signed_overflow. rewrite Addresses.mux_run.
      change (truth (compute F.word64 s pins)) with (integer (s Op)).
      unfold overflow,NumWords.sign. destruct (integer (s Op));
        match goal with
        | |- context [field ?k 1 _] =>
          change (N.land (field k 1 (s A))
            (N.lor (1-s Sign) (flag (negb (field 0 k (s A) =? 0))))=
          flag (truth (field k 1 (s A)) &&
            (negb b || negb (s A mod modulus k =? 0))));
          rewrite S,NumWords.low,FloatCompare.flip,Addresses.or_flag;
          rewrite <-Addresses.and_flag;f_equal;apply BusStep.one;apply N.mod_lt;discriminate
        end. }
    unfold invalid. rewrite Choice.either8,FloatCompare.and1,FloatCompare.not1,Addresses.mux_run,
      (bool_signal F.word64 _ O).
    change (truth (compute F.word64 s pins)) with (integer (s Op)).
    change (truth (compute F.unsigned s pins)) with (unsigned (s Op)).
    change (compute (Logic.nonzero (cut 32 32 U.a)) s pins) with
      (flag (negb (field 32 32 (s A) =? 0))).
    change (compute (band U.sign (Logic.nonzero U.a)) s pins) with
      (N.land (s Sign) (flag (negb (s A =? 0)))).
    rewrite S. FloatCompare.flags. unfold rejected.
    destruct (unsigned (s Op));[rewrite Addresses.or_flag;reflexivity|].
    rewrite <-Addresses.or_flag. f_equal. exact Q.
  Qed.
  Lemma limit s w u b :
    running s Limit -> floating (s Op)=true -> integer (s Op)=w -> unsigned (s Op)=u ->
    s Sign=flag b -> s Fault=0 ->
    conforms s 2 (R.check w u (T.signed b (Z.of_N (s A)))).
  Proof.
    intros G X P Q H D.
    pose proof (Machine.bound _ (proj1 G) A) as L. change (s A<2^64) in L.
    pose proof (fire _ _ G) as V.
    assert (Z:running (step s) Finish).
    { apply (proceed _ _ _ G ltac:(discriminate)).
      rewrite (Stages.once _ _ _ G) by (try discriminate;reflexivity). reflexivity. }
    pose proof (test _ _ _ _ (proj1 G) P Q H) as K. rewrite correct in K by exact L.
    assert (A0:step s Fault=if R.fits w u (T.signed b (Z.of_N (s A))) then 0 else 3).
    { rewrite (Stages.once _ _ _ G) by (try discriminate;reflexivity).
      change (Cycle.operation (number Limit)) with U.limit.
      unfold U.limit,Logic.when_,execute. cbn [Logic.seqp List.fold_right].
      rewrite !Cycle.both_run,Cycle.if_run. fold invalid. rewrite K,truth_flag.
      destruct (R.fits _ _ _);[exact D|reflexivity]. }
    unfold R.check. destruct (R.fits _ _ _) eqn:E.
    - change (calculated s 2 (Linear.raw (I.pack w (T.signed b (Z.of_N (s A))))) 0).
      rewrite I.raw_pack. refine (NumericPath.extend _ 1 _ 1 _ _ (tick V) _).
      apply NumWords.finish;[exact Z| |exact A0].
      unfold NumWords.result. rewrite (frozen _ Op V eq_refl),X.
      rewrite (Stages.once _ _ C G) by (try discriminate;reflexivity).
      change (compute (Logic.choose64 F.word64 U.int_out) s pins=I.bits w (T.signed b (Z.of_N (s A)))).
      unfold U.int_out. rewrite NumWords.masked,Addresses.mux_run,Carry.sum,(Carry.neg _ _ G) by auto.
      change (truth (compute F.word64 s pins)) with (integer (s Op)).
      change (compute U.sign s pins) with (s Sign). rewrite H,P,truth_flag.
      pose proof (DivPath.apply_sign w b _ L) as B0.
      rewrite N.mod_small in B0 by (exact (R.small _ _ _ _ E)). exact B0.
    - split;[discriminate|]. exists (NumWords.result (step s Op) (step s C)).
      refine (NumericPath.extend _ 1 _ 1 _ _ (tick V) _).
      exact (NumWords.finish _ _ _ Z eq_refl A0).
  Qed.
End IntLimit.
