(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals Psatz.
From Flocq Require Import Core.Core IEEE754.Binary.
From WAFER Require Export Trial.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue.
Module QuotientClock.
  Module P:=PackClock.
  Module R:=Residual.
  Module T:=Sticky.
  Module L:=UnpackPair.
  Module D:=Trial.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition last:=both
    (put A (cat (cut 1 63 U.digit) (bor (Logic.atbit 0 U.digit) (Logic.nonzero U.remainder))))
    (Logic.ngoto Normal).
  Definition again:=Logic.seqp [put A (U.shl U.remainder);put C U.digit;U.tick].
  Lemma clock s : running s Quotient ->
    P.row s (if s Count =? 1 then last else again).
  Proof.
    intros G r O X Y0. rewrite (Stages.once _ _ _ G O X Y0).
    change (Cycle.operation (number Quotient)) with U.quotient.
    unfold U.quotient,execute. rewrite Cycle.if_run.
    change (compute (Logic.is U.n 1) s pins) with (flag (s Count =? 1)).
    rewrite truth_flag. destruct (s Count =? 1);reflexivity.
  Qed.
  Record live s (n:nat) w b k x d:Prop:={
    active:P.active s Quotient w b (s A) k;
    divisor:s B=d;
    top:Unpack.top d;
    small:s A<2*d;
    compact:s C*2^N.of_nat n<2^62;
    count:s Count=N.of_nat n+1;
    limit:(n<=62)%nat;
    dividend:x=(2*s C*d+s A)*2^N.of_nat n
  }.
  Lemma next s n w b k x d :
    live s (S n) w b k x d -> live (step s) n w b k x d.
  Proof.
    intros [G <- B0 M V H L0 F0]. pose proof (P.live _ _ _ _ _ _ G) as U0.
    pose proof (clock _ U0) as J. rewrite Nat2N.inj_succ in V,H,F0.
    rewrite (proj2 (N.eqb_neq (s Count) 1) ltac:(lia)) in J.
    pose proof (D.quotient _ U0) as Q. pose proof (D.lt _ _ M) as X.
    assert (TC:step s C=D.digit (s A) (s B) (s C)).
    { P.field_clock J. exact (D.append _ _ _ Q ltac:(pose proof (D.bounded _ _ V);lia)). }
    assert (TA:step s A=D.rem (s A) (s B)*2).
    { P.field_clock J. change (compute (U.shl U.remainder) s pins=D.rem (s A) (s B)*2).
      rewrite Stages.shl,(D.remainder _ _ _ Q). apply N.mod_small. unfold Unpack.top in B0. lia. }
    constructor;try assumption.
    - eapply P.advance;[exact G|discriminate| | | |reflexivity|];P.field_clock J;
        destruct G;try assumption. exact (proj2 (proj2 (proj2 U0))).
    - P.field_clock J.
    - lia.
    - rewrite TC. apply D.next;[exact V|lia].
    - P.field_clock J. change (compute (Logic.dec U.n) s pins=N.of_nat n+1).
      rewrite (Stages.tick _ (proj1 U0) ltac:(lia)). lia.
    - lia.
    - rewrite F0,N.pow_succ_r',D.step_digit,TA,TC. ring.
  Qed.
  Definition result (s:file):=R.collect (D.digit (s A) (s B) (s C)) (R.nz (D.rem (s A) (s B))).
  Lemma finish s w b k x d :
    live s 0 w b k x d -> P.active (step s) Normal w b (result s) k /\ R.agrees (result s) x d.
  Proof.
    intros [G <- B0 M V H L0 F0]. pose proof (P.live _ _ _ _ _ _ G) as U0.
    pose proof (clock _ U0) as J. rewrite H in J. change (P.row s last) in J.
    pose proof (D.quotient _ U0) as Q. pose proof (D.lt _ _ M) as X.
    change (s C*1<2^62) in V. change (x=(2*s C*s B+s A)*1) in F0.
    split.
    - eapply P.advance;[exact G|discriminate| | | | |];P.field_clock J;
        destruct G;try assumption.
      change (compute U.digit s pins/2 mod 2^63*2+
        N.lor (field 0 1 (compute U.digit s pins)) (flag (negb (compute U.remainder s pins =? 0)))=result s).
      rewrite (D.append _ _ _ Q ltac:(lia)),(D.remainder _ _ _ Q),low.
      rewrite N.mod_small by (apply N.Div0.div_lt_upper_bound;pose proof (D.small (s A) (s B) (s C));lia).
      change (clip 1 (D.digit (s A) (s B) (s C))) with (D.digit (s A) (s B) (s C) mod 2).
      rewrite RoundBits.odd_bit,Addresses.or_flag,orb_comm. reflexivity.
    - apply R.view;[rewrite F0,N.mul_1_r,D.step_digit;reflexivity|exact X].
  Qed.

  Theorem iterate n s w b k x d :
    live s n w b k x d ->
    exists t u, moves s (n+1) t /\ P.active t Normal w b u k /\ R.agrees u x d.
  Proof.
    revert s. induction n as [|n IH];intros s H;
      pose proof (tick (fire _ _ (P.live _ _ _ _ _ _ (active _ _ _ _ _ _ _ H)))) as V.
    - exists (step s),(result s). split;[assumption|]. exact (finish _ _ _ _ _ _ H).
    - destruct (IH _ (next _ _ _ _ _ _ _ H)) as [t [u [Q J]]].
      exists t,u. split;[exact (then_ V Q)|exact J].
  Qed.
  Theorem divide s w b i j :
    L.initial s w b false (i-j) -> Unpack.top (s A) -> Unpack.top (s B) ->
    exists t u, moves s 63 t /\ P.active t Normal w b u (i-j) /\
      2^61<=u /\ T.models 2 u (i-j) (T.real (s A) i/T.real (s B) j)%R.
  Proof.
    intros [G [Z [D0 V]]] [HA LA] [HB LB].
    assert (X:live s 62 w b (i-j) (s A*2^62) (s B)).
    { constructor;try assumption;try reflexivity;try (rewrite D0;reflexivity).
      all:try (split;assumption);try lia;now rewrite D0,N.mul_0_r,N.mul_0_l,N.add_0_l.
    }
    destruct (iterate _ _ _ _ _ _ _ X) as [t [u [Q [Y0 H]]]].
    exists t,u. split;[exact Q|]. split;[exact Y0|]. split.
    - exact (R.bound _ _ _ H ltac:(nia)).
    - rewrite <-R.quotient by lia. exact (R.model _ _ _ _ H ltac:(lia)).
  Qed.
End QuotientClock.
