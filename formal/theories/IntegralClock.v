(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals Psatz.
From Flocq Require Import Core.Core IEEE754.Binary.
From Sable Require Export IntegralGrid.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue IntegralReal.
Module IntegralClock.
  Module R0:=RoundBits.
  Module D:=IntegralGrid.
  Module P:=PackClock.
  Module C0:=NormalClock.
  Module E:=Exponent.
  Local Opaque Clock.next step.
  Local Open Scope N_scope.
  Lemma inc s d b a :
    FloatIssue.fn (s Op)=code d -> s Sign=flag b -> s A=a ->
    compute U.inc_whole s pins=flag (D.more (direction d b) a).
  Proof.
    intros J H M.
    change ((if truth (flag (FloatIssue.fn (s Op) =? 2)) then
                N.land (1-s Sign) (flag (negb (field 0 2 (s A) =? 0))) else
              if truth (flag (FloatIssue.fn (s Op) =? 3)) then
                N.land (s Sign) (flag (negb (field 0 2 (s A) =? 0))) else
              N.land (N.land (flag (FloatIssue.fn (s Op) =? 5)) (field 1 1 (s A)))
                (N.lor (field 2 1 (s A)) (field 0 1 (s A))))=flag (D.more (direction d b) a)).
    rewrite J,H,M,!low,!truth_flag. destruct d.
    - change (N.land (1-flag b) (flag (negb (a mod 4 =? 0)))=flag (D.more (direction ceil_ b) a)).
      replace (1-flag b) with (flag (negb b)) by (destruct b;reflexivity).
      rewrite Addresses.and_flag. destruct b;reflexivity.
    - change (N.land (flag b) (flag (negb (a mod 4 =? 0)))=flag (D.more (direction floor_ b) a)).
      rewrite Addresses.and_flag. destruct b;reflexivity.
    - reflexivity.
    - change (N.land (N.land 1 (a/2 mod 2)) (N.lor (a/4 mod 2) (a mod 2))=
        flag (R0.increment 2 a)).
      replace (a mod 2) with (flag (negb (a mod 2 =? 0))) by (symmetry;apply R0.odd_bit).
      replace (N.land 1 (a/2 mod 2)) with (a/2 mod 2)
        by (rewrite R0.odd_bit;destruct (R0.odd (a/2));reflexivity).
      exact (R0.ties 2 a ltac:(lia)).
  Qed.
  Lemma sum s d b a :
    running s Integral -> FloatIssue.fn (s Op)=code d -> s Sign=flag b -> s A=a -> a<2^63 ->
    compute U.sum s pins=a+flag (D.more (direction d b) a)*4.
  Proof.
    intros G J H M L. rewrite Carry.sum,(Carry.total _ (proj1 G)).
    assert (U0:Carry.wide (compute U.partial s pins) (compute U.term s pins)
      (truth (compute U.do_sub s pins))=s A+(compute U.inc_whole s pins*4+0)).
    { rewrite (Carry.at_mode _ _ G). reflexivity. }
    rewrite U0,(inc _ _ _ _ J H M),M,N.add_0_r.
    pose proof (flag_bound (D.more (direction d b) a)). apply N.mod_small;lia.
  Qed.
  Definition stop:=Logic.seqp [put A (Logic.zeros 2 (cut 2 62 U.sum));
                              Logic.putn EA 60;Logic.ngoto Normal].
  Lemma clock s w b a k :
    P.active s Integral w b a k -> E.valid k ->
    P.row s (if (k <? 60)%Z && (2 <=? a) then U.jam_a else stop).
  Proof.
    intros [G H X Z0 F0 M K] D0 r O V L.
    rewrite (Stages.once _ _ r G O V L).
    change (Cycle.operation (number Integral)) with U.integral.
    unfold U.integral,execute. rewrite Cycle.if_run.
    change (compute (band (Mirror.cmp true cLt U.ea (lit 13 60)) (Logic.ge U.a 2)) s pins)
      with (N.land (flag (Words.signed 13 (s EA) <? 60)%Z) (flag (negb (s A <? 2)))).
    rewrite K,(E.signed _ D0),M,Addresses.and_flag,truth_flag.
    replace (negb (a <? 2)) with (2<=?a) by (apply N.leb_antisym).
    destruct ((k <? 60)%Z && (2 <=? a));reflexivity.
  Qed.

  Lemma finish s w d b a k x y :
    P.active s Integral w b a k -> FloatIssue.fn (s Op)=code d -> P.row s stop ->
    a<2^63 -> T.models 2 a 60 x ->
    PackReal.result w b (IZR (whole (direction d b) x)) y ->
    calculated s 130 (W.raw w y) 0.
  Proof.
    intros G J A0 L X Y0. pose proof (P.live _ _ _ _ _ _ G) as U0.
    apply (NumericPath.extend _ 1 _ 129 _ _ (tick (fire _ _ U0))).
    rewrite <-(D.completed _ a x X) in Y0.
    refine (Normalize.exact _ _ _ _ 60 _ _ ltac:(lia) Y0).
    eapply P.advance;[exact G|discriminate| | | | |];P.field_clock A0;
      destruct G as [K H E0 S0 F1 M Z0];try assumption.
    change (compute U.sum s pins/4 mod 2^62 * 4 + 0 =D.end_value (direction d b) a * 4).
    rewrite (sum _ _ _ _ K J S0 M L),N.add_0_r,N.mod_small.
    - unfold D.end_value. rewrite N.div_add by lia. reflexivity.
    - apply N.Div0.div_lt_upper_bound. pose proof (flag_bound (D.more (direction d b) a)). lia.
  Qed.
  Lemma loop n s w d b a k x y :
    P.active s Integral w b a k -> FloatIssue.fn (s Op)=code d ->
    a<2^63 -> a<2^(N.of_nat n+1) -> (-1022<=k<=60)%Z ->
    T.models 2 a k x -> (0<x)%R ->
    PackReal.result w b (IZR (whole (direction d b) x)) y ->
    calculated s (n+130) (W.raw w y) 0.
  Proof.
    revert s a k. induction n as [|n IH];intros s a k G J L D0 Q0 H X Y0;
      pose proof (clock _ _ _ _ _ G ltac:(unfold E.valid;lia)) as U0.
    - change (a<2) in D0. rewrite (proj2 (N.leb_gt 2 a) D0),andb_false_r in U0.
      exact (finish _ _ _ _ _ _ _ _ G J U0 L (D.early _ _ _ H ltac:(lia) ltac:(lia) X) Y0).
    - destruct (Z.ltb_spec k 60) as [L0|L0];cbn [andb] in U0.
      + destruct (N.leb_spec 2 a) as [B0|B0].
        * pose proof (fire _ _ (P.live _ _ _ _ _ _ G)) as C1.
          apply (NumericPath.extend _ 1 _ (n+130) _ _ (tick C1)).
          refine (IH _ _ _ (C0.right _ _ _ _ _ _ G ltac:(discriminate) U0) _ _ _ _
            (T.right _ _ _ (T.four _ _ _ H)) X Y0).
          -- now rewrite (frozen _ Op C1 eq_refl).
          -- pose proof (T.decreases a ltac:(lia)). lia.
          -- apply T.power;[lia|]. rewrite Nat2N.inj_succ in D0.
             now replace (N.of_nat n+1) with (N.succ (N.of_nat n)) by lia.
          -- lia.
        * eapply NumericPath.relax;[exact (finish _ _ _ _ _ _ _ _ G J U0 L
            (D.early _ _ _ H ltac:(lia) ltac:(lia) X) Y0)|lia].
      + replace k with 60%Z in H by lia.
        eapply NumericPath.relax;[exact (finish _ _ _ _ _ _ _ _ G J U0 L H Y0)|lia].
  Qed.
End IntegralClock.
