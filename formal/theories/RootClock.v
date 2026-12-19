(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals Psatz.
From Flocq Require Import Core.Core IEEE754.Binary.
From Sable Require Export RootBits.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue.
Module RootClock.
  Module P:=PackClock.
  Module T:=Sticky.
  Module D:=Trial.
  Module R0:=RootBits.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition last:=both
    (put A (cat (Logic.bits_lo 62 U.digit) (cat (lit 1 0) (Logic.nonzero U.remainder))))
    (Logic.ngoto Round).
  Definition again:=Logic.seqp [put A (Logic.zeros 2 (Logic.bits_lo 62 U.a));
    put B U.remainder;put C U.digit;U.tick].
  Lemma clock s : running s Root ->
    P.row s (if s Count =? 1 then last else again).
  Proof.
    intros G r O X Y0. rewrite (Stages.once _ _ _ G O X Y0).
    change (Cycle.operation (number Root)) with U.root.
    unfold U.root,execute. rewrite Cycle.if_run.
    change (compute (Logic.is U.n 1) s pins) with (flag (s Count =? 1)).
    rewrite truth_flag. destruct (s Count =? 1);reflexivity.
  Qed.
  Definition digit (s:file):=R0.digit (s A) (s B) (s C).
  Definition rem (s:file):=R0.rem (s A) (s B) (s C).
  Lemma inputs s :
    running s Root -> s B<=2*s C -> s C<2^60 ->
    D.signals s (R0.part (s A) (s B)) (R0.test (s C)).
  Proof.
    intros G X V. pose proof (Machine.bound _ (proj1 G) A) as H.
    change (s A<2^64) in H. constructor;[exact (proj1 G)|..];
      rewrite (Carry.at_mode _ _ G).
    - change (field 0 62 (s B)*4+(s A/2^62 mod 4)=s B*4+s A/2^62).
      rewrite low. unfold clip. rewrite !N.mod_small;
        [reflexivity|apply N.Div0.div_lt_upper_bound;lia|change (s B<2^62);lia].
    - change (field 0 62 (s C)*4+1=s C*4+1). rewrite low.
      unfold clip. rewrite N.mod_small;[reflexivity|change (s C<2^62);lia].
    - reflexivity.
  Qed.
  Record live s (n:nat) w b k x:Prop:={
    active:P.active s Root w b (s A) k;
    bounded:s B<=2*s C;
    compact:s C*2^(N.of_nat n+2)<2^62;
    count:s Count=N.of_nat n+1;
    limit:(n<=60)%nat;
    radicand:x*2^64=R0.value (s A) (s B) (s C)*4^(N.of_nat n+1)
  }.
  Lemma signals s n w b k x :
    live s n w b k x ->
    compute U.remainder s pins=rem s /\ compute U.digit s pins=digit s /\ digit s<2^61.
  Proof.
    intros [G H L V K M]. rewrite N.pow_add_r,N.mul_assoc in L.
    assert (Z:s C*2^N.of_nat n<2^60) by (change (s C*2^N.of_nat n*4<2^62) in L;lia).
    assert (Y0:s C<2^60) by (pose proof (N.pow_nonzero 2 (N.of_nat n) ltac:(lia));nia).
    pose proof (inputs _ (P.live _ _ _ _ _ _ G) H Y0) as Q.
    split;[exact (D.remainder _ _ _ Q)|]. split;[exact (D.append _ _ _ Q ltac:(lia))|].
    unfold digit,R0.digit. pose proof (D.small (R0.part (s A) (s B)) (R0.test (s C)) (s C)). lia.
  Qed.

  Lemma next s n w b k x :
    live s (S n) w b k x -> live (step s) n w b k x.
  Proof.
    intro G0. destruct (signals _ _ _ _ _ _ G0) as [R [Z Y0]].
    destruct G0 as [G M V H L0 F0]. pose proof (P.live _ _ _ _ _ _ G) as U0.
    pose proof (clock _ U0) as J. rewrite Nat2N.inj_succ in V,H,F0.
    rewrite (proj2 (N.eqb_neq (s Count) 1) ltac:(lia)) in J.
    pose proof (Machine.bound _ (proj1 U0) A) as X. change (s A<2^64) in X.
    assert (TC:step s C=digit s) by (P.field_clock J;exact Z).
    assert (TB:step s B=rem s) by (P.field_clock J;exact R).
    assert (TA:step s A=R0.shift (s A)).
    { P.field_clock J. change (field 0 62 (s A)*4+0=R0.shift (s A)).
      now rewrite N.add_0_r,low. }
    constructor.
    - eapply P.advance;[exact G|discriminate| | | |reflexivity|];P.field_clock J;
        destruct G;try assumption. exact (proj2 (proj2 (proj2 U0))).
    - rewrite TB,TC. exact (proj1 (R0.sqrt_digit _ _ _ X M)).
    - rewrite TC. apply D.next;[|lia]. now rewrite <-N.add_succ_l.
    - P.field_clock J. change (compute (Logic.dec U.n) s pins=N.of_nat n+1).
      rewrite (Stages.tick _ (proj1 U0) ltac:(lia)). lia.
    - lia.
    - rewrite TA,TB,TC,F0,N.add_succ_l,N.pow_succ_r'. unfold digit,rem.
      rewrite (R0.next _ _ _ X M). ring.
  Qed.
  Definition result s:=R0.packed (digit s) (rem s).
  Lemma finish s w b k x :
    live s 0 w b k x ->
    P.active (step s) Round w b (result s) k /\ x=digit s*digit s+rem s /\ rem s<=2*digit s.
  Proof.
    intro G0. destruct (signals _ _ _ _ _ _ G0) as [R [Z Y0]].
    destruct G0 as [G M V H L0 F0]. pose proof (P.live _ _ _ _ _ _ G) as U0.
    pose proof (clock _ U0) as J. rewrite H in J. change (P.row s last) in J.
    pose proof (Machine.bound _ (proj1 U0) A) as X. change (s A<2^64) in X.
    split.
    - eapply P.advance;[exact G|discriminate| | | | |];P.field_clock J;
        destruct G;try assumption.
      change (field 0 62 (compute U.digit s pins)*4+
           flag (negb (compute U.remainder s pins =? 0))=result s).
      rewrite Z,R,low. unfold clip. rewrite N.mod_small by (change (digit s<2^62);lia). reflexivity.
    - split;[exact (R0.last _ _ _ _ X M F0)|exact (proj1 (R0.sqrt_digit _ _ _ X M))].
  Qed.
  Lemma iterate n s w b k x :
    live s n w b k x ->
    exists t q r, moves s (n+1) t /\ P.active t Round w b (R0.packed q r) k /\
      x=q*q+r /\ r<=2*q.
  Proof.
    revert s. induction n as [|n IH];intros s H;
      pose proof (tick (fire _ _ (P.live _ _ _ _ _ _ (active _ _ _ _ _ _ H)))) as V.
    - exists (step s),(digit s),(rem s). split;[assumption|]. exact (finish _ _ _ _ _ H).
    - destruct (IH _ (next _ _ _ _ _ _ H)) as [t [q [r [Q J]]]].
      exists t,q,r. split;[exact (then_ V Q)|exact J].
  Qed.
  Theorem root s w b k a y :
    P.active s Root w b a k -> s B=0 -> s C=0 -> s Count=61 ->
    2^62<=a<2^64 -> (PackClock.minimum w<=k<=1024)%Z ->
    PackReal.result w b (sqrt (T.real a (2*k))) y ->
    calculated s 64 (W.raw w y) 0.
  Proof.
    intros G B0 C0 J L K H. pose proof (P.mant _ _ _ _ _ _ G) as M.
    assert (X:live s 60 w b k (a*2^58)).
    { constructor;try assumption;try reflexivity.
      - now rewrite M.
      - lia.
      - rewrite C0. reflexivity.
      - rewrite M,C0,B0. change (4^(N.of_nat 60+1)) with (2^58*2^64).
        unfold R0.value. ring. }
    destruct (iterate _ _ _ _ _ _ X) as [t [q [r [Q [Y0 [E0 D0]]]]]].
    apply (NumericPath.extend _ 61 _ 3 _ _ Q).
    refine (PackReal.calculate _ _ _ _ _ _ _ Y0 _ ltac:(lia) (R0.model _ _ _ _ E0 D0) _ H).
    - pose proof (R0.bounds _ _ _ L E0 D0). unfold P.ready. lia.
    - apply sqrt_lt_R0. eapply T.positive;[apply (T.exact 2)|lia].
  Qed.
End RootClock.
