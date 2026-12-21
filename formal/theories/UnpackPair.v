(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals Psatz.
From Flocq Require Import Core.Core IEEE754.Binary.
From WAFER Require Export Unpack.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue.
Module UnpackPair.
  Module T:=Sticky.
  Module P:=PackClock.
  Module E:=Exponent.
  Module L:=Unpack.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition fn (mul:bool):=if mul then 9 else 10.
  Definition phase (mul:bool):=if mul then Product else Quotient.
  Definition combination (mul:bool) k d := (if mul then k+d else k-d)%Z.
  Definition pair s w b mul k d :=
    P.active s Unpack w b (s A) k /\ s EB=E.enc d /\ s Sticky=0 /\
    FloatIssue.fn (s Op)=fn mul.
  Definition initial s w b mul k:=
    P.active s (phase mul) w b (s A) k /\ s Sticky=0 /\ s C=0 /\ s Count=63.
  Lemma enter s w b mul k d :
    pair s w b mul k d -> L.top (s A) -> L.top (s B) ->
    initial (step s) w b mul (combination mul k d) /\ step s A=s A /\ step s B=s B.
  Proof.
    intros [G [V [D H]]] X Y0. pose proof (P.live _ _ _ _ _ _ G) as O.
    assert (K:FloatIssue.fn (s Op)<>6) by (rewrite H;destruct mul;discriminate).
    pose proof (L.paired _ O X (proj2 Y0) K) as J.
    rewrite (proj2 (N.leb_le _ _) (proj1 Y0)) in J.
    assert (Q:truth (compute (Logic.is F.fn 9) s pins)=mul).
    { rewrite FloatSpecial.key,H,truth_flag. destruct mul;reflexivity. }
    assert (J0:P.row s (both (Logic.putn C 0) (Logic.seqp [
      Logic.putn Count 63;put EA (mux (Logic.is F.fn 9) (plus U.ea U.eb) (minus U.ea U.eb));
      if mul then Logic.ngoto Product else Logic.ngoto Quotient]))).
    { intros r A0 B0 D0. rewrite J by assumption.
      unfold L.arithmetic,execute,Logic.seqp. cbn [List.fold_right].
      rewrite !Cycle.both_run,Cycle.if_run,Q. destruct mul;reflexivity. }
    clear J. rename J0 into J.
    assert (M:step s NState=number (phase mul)).
    { P.field_clock J.
      destruct mul;reflexivity. }
    assert (R:step s EA=E.enc (combination mul k d)).
    { P.field_clock J.
      destruct mul.
      all:match goal with |- _ = ?x => change ((if truth (compute (Logic.is F.fn 9) s pins)
        then clip 13 (s EA+s EB) else clip 13 (modulus 13+s EA-s EB))=x) end;
      rewrite Q,V,(P.exp _ _ _ _ _ _ G),?E.add,?E.sub;reflexivity. }
    split;[unfold initial;split|split];try (P.field_clock J;destruct mul;reflexivity).
    - eapply P.advance;[exact G|discriminate|exact M| | |reflexivity|exact R];P.field_clock J;
        destruct G;destruct mul;assumption.
    - repeat split;P.field_clock J;destruct mul;try reflexivity;assumption.
  Qed.
  Lemma prepare s w b mul k d :
    pair s w b mul k d -> 0 < s A<2^63 -> 0 < s B<2^63 ->
    (-1022<=k<=1024)%Z -> (-1022<=d<=1024)%Z ->
    exists n t u, (n<=125)%nat /\ moves s n t /\ (-2200<=u<=2200)%Z /\
      initial t w b mul u /\ L.top (t A) /\ L.top (t B) /\
      exists i j, u=combination mul i j /\
      T.real (t A) i=T.real (s A) k /\ T.real (t B) j=T.real (s B) d.
  Proof.
    intros [G [V [D H]]] X Y0 K Q.
    destruct G as [G X0 D0 H0 F0 _ R].
    assert (A0:L.moving s false) by (split;[exact G|split;[exact (proj2 Y0)|discriminate]]).
    destruct (L.normalize s false k A0 X R)
      as [t [m [i [M [M0 [[G0 _] [Z [L0 [J [I U0]]]]]]]]]].
    cbn [L.limb L.power negb] in Z,L0,J,U0.
    assert (XT:t Op=s Op) by (apply Z;left;reflexivity).
    assert (YB:t B=s B) by (apply Z;tauto).
    assert (YE:t EB=E.enc d) by (rewrite Z by tauto;assumption).
    assert (B0:L.moving t true).
    { unfold L.moving. split;[assumption|]. split;[exact (proj2 L0)|]. intro.
      split;[exact L0|]. rewrite XT,H. destruct mul;discriminate. }
    destruct (L.normalize t true d B0 ltac:(change (0 < t B<2^63);lia) YE)
      as [v [n [j [N0 [N1 [[G1 _] [Z0 [L1 [J1 [I1 U1]]]]]]]]]].
    cbn [L.limb L.power negb] in Z0,L1,J1,U1.
    assert (P0:pair v w b mul i j).
    { split;[constructor|split;[exact J1|split]];try reflexivity;try assumption;
        repeat rewrite Z0 by (cbn [L.limb L.power negb];intuition reflexivity);try assumption;
        rewrite Z by (cbn [L.limb L.power negb];intuition reflexivity);assumption. }
    assert (XA:v A=t A) by (apply Z0;tauto).
    destruct (enter _ _ _ _ _ _ P0 ltac:(rewrite XA;assumption) L1) as [F1 [F2 F3]].
    exists (m+(n+1))%nat,(step v),(combination mul i j). split;[lia|].
    split;[exact (then_ M0 (then_ N1 (tick (fire _ _ G1))))|].
    change (Z.of_nat 62) with 62%Z in I,I1.
    split;[destruct mul;unfold combination;lia|]. split;[exact F1|].
    rewrite F2,F3,XA. split;[assumption|]. split;[assumption|].
    exists i,j. rewrite YB in U1. auto.
  Qed.
End UnpackPair.
