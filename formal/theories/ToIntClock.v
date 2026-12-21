(* SPDX-License-Identifier: Apache-2.0 *)
(* A negative exponent terminates immediately. Otherwise at most 62
   right shifts precede the final one-bit alignment and limit test. *)
From WAFER Require Export IntLimit.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue NumericInstruction.
Module ToIntClock.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module E:=Exponent.
  Module R:=IntRange.
  Module T:=Truncate.
  Module I:=WasmWord.
  Lemma prefix s n t k y :
    moves s n t -> conforms t k y -> conforms s (n+k)%nat y.
  Proof.
    intros M0. destruct y as [v|f];[apply (NumericPath.extend _ _ _ _ _ _ M0)|].
    intros [A [v Y0]]. split;[exact A|]. exists v. exact (NumericPath.extend _ _ _ _ _ _ M0 Y0).
  Qed.
  Lemma relax s n k y :
    conforms s n y -> (n<=k)%nat -> conforms s k y.
  Proof.
    destruct y as [v|f];[apply NumericPath.relax|].
    intros [A [v Y0]] H. split;[exact A|]. exists v. exact (NumericPath.relax _ _ _ _ _ Y0 H).
  Qed.
  Definition over:=both (Logic.putn Fault 3) (Logic.ngoto Finish).
  Definition under:=both (Logic.putn C 0) (Logic.ngoto Finish).
  Definition again:=both (put A (U.shr U.a)) (put EA (Logic.inc U.ea)).
  Definition align k:=both (if (k =? 63)%Z then put A (U.shl U.a) else skip) (Logic.ngoto Limit).
  Definition action k:=
    if (63 <? k)%Z then over else if (k <? 0)%Z then under else
    if (k <? 62)%Z then again else align k.
  Definition row (s:file) p := forall r,observation r=false -> r<>State -> r<>Done ->
      step s r=execute p s pins r.
  Lemma clock s k :
    running s ToInt -> s EA=E.enc k -> E.valid k -> row s (action k).
  Proof.
    intros G H V r O U0 D. rewrite (Stages.once _ _ _ G O U0 D).
    change (Cycle.operation (number ToInt)) with U.to_int.
    unfold U.to_int,execute,Logic.when_. rewrite !Cycle.if_run,!Cycle.both_run,Cycle.if_run.
    change (compute (Mirror.cmp true cGt U.ea (lit 13 63)) s pins)
      with (flag (63 <? Words.signed 13 (s EA))%Z).
    change (compute (Mirror.cmp true cLt U.ea (lit 13 62)) s pins)
      with (flag (Words.signed 13 (s EA) <? 62)%Z).
    change (compute (Logic.atbit 12 U.ea) s pins) with (field 12 1 (s EA)).
    change (compute (Logic.is U.ea 63) s pins) with (flag (s EA =? 63)).
    rewrite H,(E.signed _ V),(E.sign _ V),!truth_flag.
    assert (L:(E.enc k =? 63)=(k =? 63)%Z).
    { pose proof (E.formula k V). destruct (Z.ltb_spec k 0),(N.eqb_spec (E.enc k) 63),
        (Z.eqb_spec k 63);unfold E.valid in *;try reflexivity;lia. }
    rewrite L. unfold action,align.
    destruct (63 <? k)%Z,(k <? 0)%Z,(k <? 62)%Z,(k =? 63)%Z;reflexivity.
  Qed.
  Record active (s:file) w u b k : Prop := {
    live:running s ToInt;
    fp:floating (s Op)=true;
    word:integer (s Op)=w;
    sign_mode:unsigned (s Op)=u;
    sign:s Sign=flag b;
    fault:s Fault=0;
    exponent:s EA=E.enc k;
    small:s A<2^63
  }.
  Ltac field J := rewrite J by (try discriminate;reflexivity);try reflexivity.
  Lemma last s w u b k :
    active s w u b k -> (62<=k<=63)%Z ->
    conforms s 3 (R.check w u (T.signed b (T.amount (s A) k))).
  Proof.
    intros [G X P Q H D A0 L] K.
    pose proof (clock _ _ G A0 ltac:(unfold E.valid;lia)) as J.
    unfold action in J. rewrite (proj2 (Z.ltb_ge 63 k) ltac:(lia)),
      (proj2 (Z.ltb_ge k 0) ltac:(lia)),(proj2 (Z.ltb_ge k 62) ltac:(lia)) in J.
    pose proof (fire _ _ G) as V.
    assert (B0:step s A=if (k =? 63)%Z then s A*2 else s A).
    { unfold align in J. rewrite J by (try discriminate;reflexivity).
      destruct (k =? 63)%Z;[|reflexivity].
      change (compute (U.shl U.a) s pins=s A*2).
      rewrite Stages.shl. apply N.mod_small. change (s A*2<2^64). lia. }
    destruct (T.last (s A) k L K) as [M0 Y0]. rewrite <-B0 in M0. rewrite <-M0.
    apply (prefix _ 1 _ 2 _ (tick V)). apply IntLimit.limit.
    - apply (proceed _ _ _ G ltac:(discriminate)). field J.
    - now rewrite (frozen _ Op V eq_refl).
    - now rewrite (frozen _ Op V eq_refl).
    - now rewrite (frozen _ Op V eq_refl).
    - field J. unfold align. destruct (k =? 63)%Z;exact H.
    - field J. unfold align. destruct (k =? 63)%Z;exact D.
  Qed.

  Lemma right s w u b k :
    active s w u b k -> (0<=k<62)%Z ->
    active (step s) w u b (k+1) /\ T.amount (step s A) (k+1)=T.amount (s A) k.
  Proof.
    intros [G X P Q H D A0 L] K.
    pose proof (clock _ _ G A0 ltac:(unfold E.valid;lia)) as J.
    unfold action in J. rewrite (proj2 (Z.ltb_ge 63 k) ltac:(lia)),
      (proj2 (Z.ltb_ge k 0) ltac:(lia)),(proj2 (Z.ltb_lt k 62) ltac:(lia)) in J.
    pose proof (fire _ _ G) as V.
    assert (B0:step s A=s A/2).
    { field J. exact (Stages.shr s U.a (proj1 G)). }
    split;[|rewrite B0;apply T.shift;lia]. constructor.
    - apply (proceed _ _ _ G ltac:(discriminate)). field J. exact (proj2 (proj2 (proj2 G))).
    - now rewrite (frozen _ Op V eq_refl).
    - now rewrite (frozen _ Op V eq_refl).
    - now rewrite (frozen _ Op V eq_refl).
    - field J. exact H.
    - field J. exact D.
    - field J. change (clip 13 (s EA+1)=E.enc (k+1)). rewrite A0. apply E.inc.
    - rewrite B0. apply N.Div0.div_lt_upper_bound. lia.
  Qed.
  Theorem iterate n s w u b k :
    active s w u b k -> (0<=k<=63)%Z -> (62-k<=Z.of_nat n)%Z ->
    conforms s (n+3) (R.check w u (T.signed b (T.amount (s A) k))).
  Proof.
    revert s k. induction n as [|n IH];intros s k G K L.
    - apply last;[exact G|lia].
    - destruct (Z.lt_ge_cases k 62) as [D|D].
      + destruct (right _ _ _ _ _ G ltac:(lia)) as [H E0].
        rewrite <-E0. apply (prefix _ 1 _ (n+3) _ (tick (fire _ _ (live _ _ _ _ _ G)))).
        exact (IH (step s) (k+1)%Z H ltac:(lia) ltac:(lia)).
      + exact (relax _ _ (S n+3)%nat _ (last _ _ _ _ _ G ltac:(lia)) ltac:(lia)).
  Qed.
  Lemma early s w u b k :
    active s w u b k -> E.valid k -> (k<0)%Z ->
    conforms s 2 (R.check w u (T.signed b (T.amount (s A) k))).
  Proof.
    intros [G X P Q H D A0 L] V K. pose proof (clock _ _ G A0 V) as J.
    unfold action in J. rewrite (proj2 (Z.ltb_ge 63 k) ltac:(lia)),(proj2 (Z.ltb_lt _ _) K) in J.
    rewrite (T.small _ _ L K). replace (T.signed b 0) with 0%Z by (destruct b;reflexivity).
    unfold R.check. rewrite R.zero. change (calculated s 2 (Linear.raw (I.pack w 0)) 0).
    rewrite I.raw_pack. replace (I.bits w 0) with 0 by (destruct w;reflexivity).
    pose proof (fire _ _ G) as W0.
    refine (NumericPath.extend _ 1 _ 1 _ _ (tick W0) _). apply NumWords.finish.
    - apply (proceed _ _ _ G ltac:(discriminate)). field J.
    - unfold NumWords.result. rewrite (frozen _ Op W0 eq_refl),X. field J.
    - field J. exact D.
  Qed.
  Lemma overflow s k :
    running s ToInt -> s EA=E.enc k -> E.valid k -> (63<k)%Z ->
    conforms s 2 (failed 3).
  Proof.
    intros G H V K. pose proof (clock _ _ G H V) as J.
    unfold action in J. rewrite (proj2 (Z.ltb_lt _ _) K) in J.
    split;[discriminate|]. exists (NumWords.result (step s Op) (step s C)).
    refine (NumericPath.extend _ 1 _ 1 _ _ (tick (fire _ _ G)) _). apply NumWords.finish.
    - apply (proceed _ _ _ G ltac:(discriminate)). field J.
    - reflexivity.
    - field J.
  Qed.
End ToIntClock.
