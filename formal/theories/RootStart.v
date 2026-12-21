(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals Psatz.
From Flocq Require Import Core.Core IEEE754.Binary.
From WAFER Require Export RootClock.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue.
Module RootStart.
  Module P:=PackClock.
  Module T:=Sticky.
  Module L:=Unpack.
  Module E:=Exponent.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition input a k:=if Z.odd k then a*2 else a.
  Lemma scaled a k : T.real (input a k) (2*(k/2))=T.real a k.
  Proof.
    pose proof (Z.div2_odd k) as H. rewrite Z.div2_div in H.
    unfold input. destruct (Z.odd k);cbn [Z.b2z] in H.
    - replace (2*(k/2))%Z with (k-1)%Z by lia. apply T.double.
    - now replace (2*(k/2))%Z with k by lia.
  Qed.
  Lemma minimum w : (P.minimum w<= -126)%Z.
  Proof. destruct w;compute;discriminate. Qed.
  Lemma bounded w k : (P.minimum w-62<=k<=1024)%Z ->
    (P.minimum w<= k/2<=1024)%Z.
  Proof.
    intro H. pose proof (minimum w).
    pose proof (Z.div_mod k 2 ltac:(lia)). pose proof (Z.mod_pos_bound k 2 ltac:(lia)). lia.
  Qed.
  Lemma entered s w k :
    P.active s Unpack w false (s A) k -> FloatIssue.fn (s Op)=6 ->
    L.top (s A) -> s B<2^63 -> E.valid k ->
    P.active (step s) Root w false (input (s A) k) (k/2) /\
    step s B=0 /\ step s C=0 /\ step s Count=61.
  Proof.
    intros G X [M H] L0 V. pose proof (P.live _ _ _ _ _ _ G) as U0.
    pose proof (L.clock _ _ U0 X H L0) as J.
    unfold L.action in J. rewrite (proj2 (N.leb_le _ _) M) in J.
    change (P.row s (both (Logic.putn C 0) L.root)) in J.
    assert (A0:step s A=input (s A) k).
    { P.field_clock J. change ((if truth (field 0 1 (s EA)) then compute (U.shl U.a) s pins
                           else s A)=input (s A) k).
      rewrite (P.exp _ _ _ _ _ _ G),(E.low _ V),truth_flag,Stages.shl.
      rewrite N.mod_small by (change (s A*2<2^64);lia). reflexivity. }
    assert (J0:step s EA=E.enc (k/2)).
    { P.field_clock J. change (field 12 1 (s EA)*4096+field 1 12 (s EA)=E.enc (k/2)).
      now rewrite (P.exp _ _ _ _ _ _ G),E.sar. }
    split;[|repeat split;P.field_clock J;change ((if truth (field 0 1 (s EA)) then 0 else 0)=0);now destruct (truth (field 0 1 (s EA)))].
    eapply P.advance;[exact G|discriminate|P.field_clock J| | |exact A0|exact J0];
      rewrite (unchanged s _ _ U0) by (try discriminate;reflexivity);destruct G;assumption.
  Qed.
  Lemma prepare s w a k y :
    P.active s Unpack w false a k -> FloatIssue.fn (s Op)=6 ->
    0<a<2^63 -> s B<2^63 -> (P.minimum w<=k<=1024)%Z ->
    PackReal.result w false (sqrt (T.real a k)) y ->
    calculated s 127 (W.raw w y) 0.
  Proof.
    intros [G X D H F0 <- V] J A0 B0 K Y0.
    assert (M:L.moving s false) by (split;[assumption|split;[assumption|discriminate]]).
    destruct (L.normalize s false k M A0 V)
      as [t [m [i [M0 [M1 [[G0 [V0 _]] [Z [L0 [E0 [I U0]]]]]]]]]].
    cbn [L.limb L.power negb] in Z,L0,E0,U0,V0.
    assert (XT:t Op=s Op) by (apply Z;left;reflexivity).
    assert (N:P.active t Unpack w false (t A) i).
    { constructor;try assumption;try reflexivity;rewrite Z by (intuition reflexivity);assumption. }
    change (Z.of_nat 62) with 62%Z in I.
    assert (Q:E.valid i) by (pose proof (P.size w);unfold E.valid;lia).
    destruct (entered _ _ _ N ltac:(now rewrite XT) L0 V0 Q) as [S0 [T0 [T1 T2]]].
    rewrite <-U0,<-(scaled (t A) i) in Y0.
    eapply NumericPath.relax.
    - apply (NumericPath.extend _ _ _ 64 _ _ (then_ M1 (tick (fire _ _ G0)))).
      refine (RootClock.root _ _ _ _ _ _ S0 T0 T1 T2 _ _ Y0).
      + unfold input. unfold L.top in L0. destruct (Z.odd i);lia.
      + apply bounded;lia.
    - lia.
  Qed.
End RootStart.
