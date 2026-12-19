(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals Psatz.
From Flocq Require Import Core.Core IEEE754.Binary.
From Sable Require Export AlignBits.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue.
Module AlignClock.
  Module P:=PackClock.
  Module E:=Exponent.
  Module R0:=AlignBits.
  Module T:=Sticky.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition again := both (put B (U.jam U.b)) (put EB (Logic.inc U.eb)).
  Definition final:=both (put A U.sum) (Logic.ngoto Normal).
  Lemma clock s k d :
    running s Align -> s EA=E.enc k -> s EB=E.enc d -> E.valid k -> E.valid d ->
    P.row s (if (k =? d)%Z || negb (1 <? s B) then Logic.ngoto States.Add else again).
  Proof.
    intros G J H K L r O X D. rewrite (Stages.once _ _ _ G O X D).
    change (Cycle.operation (number Align)) with U.align.
    unfold U.align,execute. rewrite Cycle.if_run.
    change (compute (bor (eqs U.ea U.eb) (Logic.le U.b 1)) s pins)
      with (N.lor (flag (s EA =? s EB)) (flag (negb (1 <? s B)))).
    rewrite J,H,Addresses.or_flag,truth_flag.
    assert (M:(E.enc k =? E.enc d)=(k =? d)%Z).
    { destruct (N.eqb_spec (E.enc k) (E.enc d)) as [Y0|Y0].
      - rewrite <-(E.signed k K),<-(E.signed d L),Y0,Z.eqb_refl. reflexivity.
      - symmetry. apply Z.eqb_neq. congruence. }
    rewrite M. destruct ((k =? d)%Z || negb (1 <? s B));reflexivity.
  Qed.
  Lemma add s w sign sub a b k :
    P.active s States.Add w sign a k -> s B=b -> s Subtract=flag sub ->
    a<2^63 -> b<=a ->
    P.active (step s) Normal w sign (R0.combine sub a b) k.
  Proof.
    intros G <- H X Y0. pose proof (P.live _ _ _ _ _ _ G) as O.
    assert (J:P.row s final).
    { intros r Q Z D. rewrite (Stages.once _ _ _ O Q Z D).
      change (Cycle.operation (number States.Add)) with U.add. unfold U.add,execute.
      rewrite Cycle.if_run,(NumWords.fp _ (proj1 O)),(P.fp _ _ _ _ _ _ G). reflexivity. }
    eapply P.advance;[exact G|discriminate| | | | |];P.field_clock J;destruct G as [K L T0 S0 F0 M E0];
      try assumption.
    change (compute U.sum s pins=R0.combine sub a (s B)).
    rewrite Carry.sum,(Carry.add _ O),H,M,truth_flag. destruct sub;unfold Carry.wide,R0.combine.
    - symmetry. apply N.mod_unique with 1;lia.
    - apply N.mod_small;lia.
  Qed.
  Record live s w sign sub a k d x:Prop:={
    active:P.active s Align w sign a k;
    operation:s Subtract=flag sub;
    power:s EB=E.enc d;
    upper:a<2^63;
    lower:s B<2^63;
    even:R0.even a;
    clean:R0.clean (s B);
    range:(-1022<=d<=k /\ k<=1024)%Z;
    order:(k=d -> s B<=a /\ (2^62<=a \/ R0.even (s B)));
    normal:(d<k)%Z -> 2^62<=a;
    model:T.models 2 (s B) d x;
    positive:(0<x)%R
  }.
  Lemma next s w sign sub a k d x :
    live s w sign sub a k d x -> P.row s again ->
    (d<k)%Z ->
    live (step s) w sign sub a k (d+1) x /\ step s B=T.jam (s B).
  Proof.
    intros [G V H A0 B0 D0 X K M L Y0 Z0] J D.
    pose proof (P.live _ _ _ _ _ _ G) as O.
    assert (S0:step s B=T.jam (s B)) by (P.field_clock J;exact (NormalClock.jam s U.b (proj1 O))).
    assert (L0:step s B<2^62) by (rewrite S0;apply (T.power _ 62);[lia|exact B0]).
    split;[|assumption]. constructor;try assumption.
    - eapply P.advance;[exact G|discriminate| | | | |];P.field_clock J;
        destruct G;try assumption. exact (proj2 (proj2 (proj2 O))).
    - P.field_clock J. exact V.
    - P.field_clock J. change (clip 13 (s EB+1)=E.enc (d+1)). now rewrite H,E.inc.
    - lia.
    - rewrite S0. apply R0.preserved;assumption.
    - lia.
    - specialize (L D). lia.
    - intros. apply L;lia.
    - rewrite S0. apply T.right,T.four,Y0.
  Qed.

  Lemma finish s w sign sub a k d x y :
    live s w sign sub a k d x -> P.row s (Logic.ngoto States.Add) ->
    (k=d \/ s B<=1) ->
    PackReal.result w sign (R0.eval sub (T.real a k) x) y ->
    calculated s 131 (W.raw w y) 0.
  Proof.
    intros [G V H A0 B0 D0 X K M L Y0 Z0] J D U0.
    pose proof (P.live _ _ _ _ _ _ G) as O.
    assert (S0:step s B=s B) by (P.field_clock J).
    assert (Q:step s Subtract=flag sub) by (P.field_clock J;assumption).
    assert (U1:s B<=a /\ (2^62<=a \/ R0.even (s B)) /\ T.models 2 (s B) k x).
    { destruct (Z.eq_dec k d) as [->|R];[specialize (M eq_refl);tauto|].
      specialize (L ltac:(lia)). split;[lia|]. split;[tauto|].
      exact (R0.tiny (s B) k d x Y0 Z0 ltac:(lia) ltac:(lia)). }
    destruct U1 as [C0 [F0 E0]].
    pose proof (NormalClock.switch _ _ _ _ _ _ _ G ltac:(discriminate) J) as G0.
    pose proof (add _ _ _ _ _ _ _ G0 S0 Q A0 C0) as G1.
    apply (NumericPath.extend _ 1 _ 130 _ _ (tick (fire _ _ O))).
    apply (NumericPath.extend _ 1 _ 129 _ _ (tick (fire _ _ (P.live _ _ _ _ _ _ G0)))).
    exact (R0.normalized _ _ _ _ _ _ _ _ _ G1 ltac:(lia) D0 X C0 F0 E0 U0).
  Qed.
  Theorem loop n s w sign sub a k d x y :
    live s w sign sub a k d x -> s B<2^(N.of_nat n+1) ->
    PackReal.result w sign (R0.eval sub (T.real a k) x) y ->
    calculated s (n+131) (W.raw w y) 0.
  Proof.
    revert s d. induction n as [|n IH];intros s d G U0 Y0;
      pose proof (active _ _ _ _ _ _ _ _ G) as V0;
      pose proof (P.live _ _ _ _ _ _ V0) as D;
      pose proof (range _ _ _ _ _ _ _ _ G) as K;
      pose proof (clock _ _ _ D (P.exp _ _ _ _ _ _ V0) (power _ _ _ _ _ _ _ _ G)
        ltac:(unfold E.valid;lia) ltac:(unfold E.valid;lia)) as J.
    - change (s B<2) in U0.
      rewrite (proj2 (N.ltb_ge 1 (s B)) ltac:(lia)),orb_true_r in J.
      exact (finish _ _ _ _ _ _ _ _ _ G J ltac:(lia) Y0).
    - destruct ((k =? d)%Z || negb (1 <? s B)) eqn:Q.
      + rewrite orb_true_iff,Z.eqb_eq,negb_true_iff,N.ltb_ge in Q.
        eapply NumericPath.relax;[exact (finish _ _ _ _ _ _ _ _ _ G J Q Y0)|lia].
      + rewrite orb_false_iff,Z.eqb_neq in Q.
        destruct (next _ _ _ _ _ _ _ _ G J ltac:(lia)) as [M H].
        apply (NumericPath.extend _ 1 _ (n+131) _ _ (tick (fire _ _ D))).
        refine (IH _ _ M _ Y0). rewrite H. apply T.power;[lia|].
        rewrite Nat2N.inj_succ in U0.
        now replace (N.of_nat n+1) with (N.succ (N.of_nat n)) by lia.
  Qed.
End AlignClock.
