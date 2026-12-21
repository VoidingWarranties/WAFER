(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals Psatz.
From Flocq Require Import Core.Core IEEE754.Binary.
From WAFER Require Export FloatReal.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue.
(* Unpack shifts either significand to bit 62. The same bound applies
   to an operand as small as the least positive subnormal. *)
Module Unpack.
  Module T:=Sticky.
  Module P:=PackClock.
  Module E:=Exponent.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition top a:=2^62<=a<2^63.
  Definition shiftL:=NormalClock.shift.
  Definition shiftR:=both (put B (U.shl U.b)) (put EB (Logic.dec U.eb)).
  Definition root:=Logic.seqp [
    Logic.when_ (Logic.atbit 0 U.ea) (put A (U.shl U.a));
    put EA (cat (Logic.atbit 12 U.ea) (cut 1 12 U.ea));
    Logic.putn B 0;Logic.putn Count 61;Logic.ngoto Root].
  Definition arithmetic:=Logic.seqp [
    Logic.putn Count 63;
    put EA (mux (Logic.is F.fn 9) (plus U.ea U.eb) (minus U.ea U.eb));
    either (Logic.is F.fn 9) (Logic.ngoto Product) (Logic.ngoto Quotient)].
  Definition action f a b:=
    both (Logic.putn C 0)
      (if 2^62 <=? a then
        if f =? 6 then root else
        if 2^62 <=? b then arithmetic else shiftR
       else shiftL).
  Lemma clock s f :
    running s Unpack -> FloatIssue.fn (s Op)=f ->
    s A<2^63 -> s B<2^63 -> P.row s (action f (s A) (s B)).
  Proof.
    intros G H A0 B0 r O Q D. rewrite (Stages.once _ _ r G O Q D).
    change (Cycle.operation (number Unpack)) with U.unpack.
    unfold U.unpack,execute,action. rewrite !Cycle.both_run,!Cycle.if_run.
    change (compute (inv (Logic.atbit 62 U.a)) s pins) with (1-field 62 1 (s A)).
    change (compute (inv (Logic.atbit 62 U.b)) s pins) with (1-field 62 1 (s B)).
    assert (Y0:compute (Logic.is F.fn 6) s pins=flag (f =? 6))
      by (rewrite FloatSpecial.key,H;reflexivity).
    rewrite Y0,(RoundBits.leading _ A0),(RoundBits.leading _ B0),truth_flag.
    destruct (2^62 <=? s A);[|reflexivity]. destruct (f =? 6);[reflexivity|].
    destruct (2^62 <=? s B);[|reflexivity].
    reflexivity.
  Qed.

  Lemma left s :
    running s Unpack -> s A<2^62 -> s B<2^63 ->
    P.row s (both (Logic.putn C 0) shiftL).
  Proof.
    intros G A0 B0. pose proof (clock s _ G eq_refl ltac:(lia) B0) as J.
    unfold action in J. now rewrite (proj2 (N.leb_gt _ _) A0) in J.
  Qed.
  Lemma paired s :
    running s Unpack -> top (s A) -> s B<2^63 -> FloatIssue.fn (s Op)<>6 ->
    P.row s (both (Logic.putn C 0) (if 2^62 <=? s B then arithmetic else shiftR)).
  Proof.
    intros G [L H] B0 X. pose proof (clock s _ G eq_refl H B0) as J.
    unfold action in J. now rewrite (proj2 (N.leb_le _ _) L),(proj2 (N.eqb_neq _ _) X) in J.
  Qed.
  Definition limb (rhs:bool):=if rhs then B else A.
  Definition power (rhs:bool):=if rhs then EB else EA.
  Definition moving s rhs:=running s Unpack /\ s (limb (negb rhs))<2^63 /\
    (rhs=true -> top (s A) /\ FloatIssue.fn (s Op)<>6).
  Definition fixed (s t:file) rhs:=forall r,
    (held r=true \/ r=Sign \/ r=Fault \/ r=Sticky \/
    r=limb (negb rhs) \/ r=power (negb rhs)) -> t r=s r.
  Lemma once s rhs k :
    moving s rhs -> s (limb rhs)<2^62 -> s (power rhs)=E.enc k ->
    moving (step s) rhs /\ fixed s (step s) rhs /\
    step s (limb rhs)=s (limb rhs)*2 /\ step s (power rhs)=E.enc (k-1).
  Proof.
    intros [G [M L]] H V.
    assert (J:P.row s (both (Logic.putn C 0) (if rhs then shiftR else shiftL))).
    { destruct rhs;[|exact (left _ G H M)].
      destruct (L eq_refl) as [A0 D]. change (s B<2^62) in H.
      pose proof (paired _ G A0 ltac:(lia) D) as T0. now rewrite (proj2 (N.leb_gt _ _) H) in T0. }
    assert (U0:fixed s (step s) rhs).
    { intros r [K|[-> |[-> |[-> |[-> | ->]]]]];[exact (frozen _ _ (fire _ _ G) K)|..];
        destruct rhs;P.field_clock J. }
    split.
    - unfold moving. split.
      + apply (proceed _ _ _ G ltac:(discriminate)).
        P.field_clock J. destruct rhs;exact (proj2 (proj2 (proj2 G))).
      + rewrite U0 by tauto. split;[exact M|]. intros ->. rewrite (U0 A),(U0 Op)
          by (cbn [negb limb];intuition reflexivity). exact (L eq_refl).
    - split;[exact U0|]. destruct rhs;split;P.field_clock J.
      + change (compute (U.shl U.b) s pins=s B*2). rewrite Stages.shl. apply N.mod_small.
        change (s B*2<2^64). change (s B<2^62) in H. lia.
      + change (clip 13 (modulus 13+s EB-1)=E.enc (k-1)).
        change (s EB=E.enc k) in V. now rewrite V,E.dec.
      + change (compute (U.shl U.a) s pins=s A*2). rewrite Stages.shl. apply N.mod_small.
        change (s A*2<2^64). change (s A<2^62) in H. lia.
      + change (clip 13 (modulus 13+s EA-1)=E.enc (k-1)).
        change (s EA=E.enc k) in V. now rewrite V,E.dec.
  Qed.

  Definition aligned n s rhs k :=
    exists t m d, (m<=n)%nat /\ moves s m t /\ moving t rhs /\ fixed s t rhs /\
      top (t (limb rhs)) /\ t (power rhs)=E.enc d /\ (k-Z.of_nat n<=d<=k)%Z /\
      T.real (t (limb rhs)) d=T.real (s (limb rhs)) k.
  Lemma ready n s rhs k : moving s rhs -> top (s (limb rhs)) ->
    s (power rhs)=E.enc k -> aligned n s rhs k.
  Proof.
    intros G J H. exists s,0%nat,k. split;[lia|]. split;[constructor|]. split;[assumption|].
    split;[intros r D;reflexivity|]. split;[assumption|]. split;[assumption|].
    split;[lia|reflexivity].
  Qed.
  Lemma align n s rhs k :
    moving s rhs -> s (limb rhs)<2^63 -> s (power rhs)=E.enc k ->
    2^62<=s (limb rhs)*2^N.of_nat n -> aligned n s rhs k.
  Proof.
    revert s k. induction n as [|n IH];intros s k M H D P0.
    - change (2^62<=s (limb rhs)*1) in P0. apply ready;[exact M|unfold top;lia|exact D].
    - destruct (N.lt_ge_cases (s (limb rhs)) (2^62)) as [L|L];
        [|apply ready;[exact M|unfold top;lia|exact D]].
      destruct (once _ _ _ M L D) as [X [F0 [A0 E0]]].
      assert (B0:2^62<=step s (limb rhs)*2^N.of_nat n).
      { rewrite Nat2N.inj_succ,N.pow_succ_r' in P0. rewrite A0,<-N.mul_assoc. exact P0. }
      destruct (IH _ _ X ltac:(lia) E0 B0) as [t [m [d [R0 [W0 [U0 [V0 [G [K [T0 T1]]]]]]]]]].
      exists t,(S m),d. split;[lia|]. split;[exact (then_ (tick (fire _ _ (proj1 M))) W0)|].
      split;[assumption|]. split;[intros r Z;rewrite V0,F0 by exact Z;reflexivity|].
      split;[assumption|]. split;[assumption|]. split;[lia|now rewrite T1,A0,T.double].
  Qed.
  Lemma normalize s rhs k :
    moving s rhs -> 0 < s (limb rhs)<2^63 -> s (power rhs)=E.enc k ->
    aligned 62 s rhs k.
  Proof.
    intros M D H. apply align;[exact M|lia|exact H|].
    change (2^62<=s (limb rhs)*2^62). lia.
  Qed.
End Unpack.
