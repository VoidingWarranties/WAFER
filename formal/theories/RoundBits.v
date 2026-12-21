(* SPDX-License-Identifier: Apache-2.0 *)
(* Rounding a nonnegative fixed-point magnitude. Quotient parity is
   needed only at the midpoint, with all less significant bits clear. *)
From WAFER Require Export FloatSeed.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue.
Module RoundBits.
  Module B:=FloatFields.
  Module S:=FloatSeed.
  Local Open Scope N_scope.
  Definition gain:=S.gain.
  Definition unit:=B.unit.
  Definition half (w:bool):=if w then 2^9 else 2^38.
  Lemma sizes w : 0<half w /\ 4<=half w /\ gain w=2*half w /\
    unit w*gain w=2^62 /\ 0<unit w /\ gain w<2^62.
  Proof. destruct w;repeat split;compute;try reflexivity;discriminate. Qed.
  Lemma positive w : 0<gain w.
  Proof. destruct w;reflexivity. Qed.
  Definition odd n := negb (n mod 2 =? 0).
  Lemma odd_bit n : n mod 2=flag (odd n).
  Proof. unfold odd,truth. apply BusStep.one,N.mod_lt;discriminate. Qed.
  Lemma zodd n : odd n=Z.odd (Z.of_N n).
  Proof.
    pose proof (odd_bit n) as E. apply (f_equal Z.of_N) in E.
    rewrite N2Z.inj_mod in E. change (Z.of_N 2) with 2%Z in E. rewrite Zmod_odd in E.
    destruct (odd n),(Z.odd (Z.of_N n));try reflexivity;discriminate.
  Qed.
  Lemma high a d :
    0<d -> a/d mod 2=flag (d <=? a mod (2*d)).
  Proof.
    intro H. pose proof (N.div_mod a (2*d) ltac:(lia)) as X.
    pose proof (N.mod_lt a (2*d) ltac:(lia)) as Y0.
    destruct (N.leb_spec d (a mod (2*d))).
    - replace (a/d) with (2*(a/(2*d))+1)
        by (apply N.div_unique with (a mod (2*d)-d);nia).
      symmetry. apply N.mod_unique with (a/(2*d));[reflexivity|reflexivity].
    - replace (a/d) with (2*(a/(2*d))) by (apply N.div_unique with (a mod (2*d));nia).
      symmetry. apply N.mod_unique with (a/(2*d));[reflexivity|now rewrite N.add_0_r].
  Qed.
  Definition choose d r n := (d <? r) || ((d =? r) && odd n).
  Definition increment d a:=choose d (a mod (2*d)) (a/(2*d)).
  Definition bits d a :=
    N.land (a/d mod 2) (N.lor (a/(2*d) mod 2) (flag (negb (a mod d =? 0)))).
  Lemma ties d a : 0<d -> bits d a=flag (increment d a).
  Proof.
    intro H. unfold bits,increment,choose. rewrite (high _ _ H),odd_bit,Addresses.or_flag,Addresses.and_flag.
    pose proof (N.div_mod a (2*d) ltac:(lia)) as X.
    pose proof (N.mod_lt a (2*d) ltac:(lia)) as Y0.
    destruct (N.leb_spec d (a mod (2*d))) as [L|L].
    - replace (a mod d) with (a mod (2*d)-d) by (apply N.mod_unique with (2*(a/(2*d))+1);nia).
      destruct (N.eqb_spec (a mod (2*d)-d) 0),(N.ltb_spec d (a mod (2*d))),
        (N.eqb_spec d (a mod (2*d)));try lia;destruct (odd _);reflexivity.
    - destruct (N.ltb_spec d (a mod (2*d))),(N.eqb_spec d (a mod (2*d)));try lia;reflexivity.
  Qed.
  Definition up w a:=flag (increment (half w) a).
  Definition rounded w a := a/gain w+up w a.
  Definition sum w a := a+up w a*gain w.
  Lemma inc_round s w : dst (s Op)=w ->
    compute U.inc_round s pins=up w (s A).
  Proof.
    intro P. unfold U.inc_round. rewrite Addresses.mux_run.
    change (truth (compute F.dst64 s pins)) with (dst (s Op)).
    rewrite P. unfold up. rewrite <-ties by apply sizes. destruct w;
      match goal with |- _ = bits ?d ?v=>
        let k:=eval cbv in (N.to_nat (N.log2 d)) in
        change (N.land (v/d mod 2) (N.lor (v/(2*d) mod 2)
                  (flag (negb (field 0 k v =? 0))))=bits d v) end;
      rewrite NumWords.low;reflexivity.
  Qed.

  Lemma total w a :
    a<2^63 -> sum w a<2^64 /\ sum w a/gain w=rounded w a /\
      rounded w a<=2*unit w /\ (2^62<=a -> unit w<=rounded w a).
  Proof.
    intro H. destruct (sizes w) as [_ [_ [_ [K [L P]]]]].
    pose proof (positive w).
    assert (I:up w a<2) by apply flag_bound.
    unfold rounded,sum.
    pose proof (N.div_mod a (gain w) ltac:(lia)).
    pose proof (N.mod_lt a (gain w) ltac:(lia)).
    assert (V:a/gain w<2*unit w) by (apply N.Div0.div_lt_upper_bound;nia).
    repeat split.
    - nia.
    - now rewrite N.div_add by lia.
    - lia.
    - intro D. assert (B0:unit w<=a/gain w) by (apply N.div_le_lower_bound;nia). lia.
  Qed.
  Lemma over w a :
    a<2^63 -> (2^63<=sum w a <-> rounded w a=2*unit w).
  Proof.
    intro H. destruct (total w a H) as [X [Y0 [K L]]].
    destruct (sizes w) as [_ [_ [_ [Q [_ _]]]]]. pose proof (positive w).
    rewrite <-Y0 in *. split.
    - intro E. assert (2*unit w<=sum w a/gain w) by (apply N.div_le_lower_bound;nia). lia.
    - intro E. pose proof (N.div_mod (sum w a) (gain w) ltac:(lia)) as D. rewrite E in D.
      replace (gain w*(2*unit w)) with (2*(unit w*gain w)) in D by ring. rewrite Q in D. apply N.le_trans with (2*2^62);[reflexivity|rewrite D;apply N.le_add_r].
  Qed.
  Lemma top w a :
    a<2^63 -> rounded w a=2*unit w ->
    2^62<=sum w a/2<2^63 /\ sum w a/2/gain w=unit w.
  Proof.
    intros H L. pose proof (proj2 (over w a H) L).
    destruct (total w a H) as [X [Y0 _]].
    split.
    - split;[apply N.div_le_lower_bound|apply N.Div0.div_lt_upper_bound];lia.
    - rewrite N.Div0.div_div,N.mul_comm,<-N.Div0.div_div,Y0,L,N.mul_comm,N.div_mul;lia.
  Qed.
  Lemma leading x :
    x<2^63 -> field 62 1 x=flag (2^62 <=? x).
  Proof.
    intro L. change (x/2^62 mod 2=flag (2^62 <=? x)).
    rewrite high by lia. rewrite N.mod_small by exact L. reflexivity.
  Qed.
End RoundBits.
