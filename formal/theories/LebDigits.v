(* SPDX-License-Identifier: Apache-2.0 *)
(* LEB arithmetic for a 70-bit right-shifting register. The mathematical
   integer is signed and unbounded. Each new group contributes seven
   bits, so padding discards exactly the old accumulator. *)
From Sable Require Export CodePort.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState.
Module LebDigits.
  Local Open Scope N_scope.
  Definition repr (n:N) (z:Z) := Z.to_N (z mod Z.of_N n).
  Lemma repr_spec n z : 0<n -> Z.of_N (repr n z)=(z mod Z.of_N n)%Z.
  Proof.
    intro L. unfold repr. apply Z2N.id.
    apply Z.mod_pos_bound. lia.
  Qed.
  Lemma repr_nat n a : a<n -> repr n (Z.of_N a)=a.
  Proof.
    intro L. apply N2Z.inj. rewrite repr_spec by lia. apply Z.mod_small. lia.
  Qed.
  Definition base n := 128^n.
  Lemma pos n : 0<base n.
  Proof. unfold base. apply N.neq_0_lt_0. apply N.pow_nonzero;lia. Qed.
  Lemma succ n : base (n+1)=128*base n.
  Proof. unfold base. rewrite N.add_1_r,N.pow_succ_r;auto;lia. Qed.
  Lemma digit n (z:Z) b : b<128 ->
    repr (base (n+1)) (Z.of_N b+128*z) = b+128*repr (base n) z.
  Proof.
    intro L. apply N2Z.inj.
    rewrite repr_spec,N2Z.inj_add,N2Z.inj_mul,repr_spec by apply pos.
    rewrite succ,N2Z.inj_mul. change (Z.of_N 128) with 128%Z.
    pose proof (pos n). pose proof (Z.mod_pos_bound z (Z.of_N (base n)) ltac:(lia)).
    pose proof (Z.div_mod z (Z.of_N (base n)) ltac:(lia)).
    symmetry. apply Z.mod_unique with (z/Z.of_N (base n))%Z;[left;lia|nia].
  Qed.
  Definition shift d b := b*2^63+d/128.
  Definition result n z d := repr (base n) z * base (10-n) + d/base n.
  Lemma combine n z d b : n<10 -> b<128 ->
    result n z (shift d b)=result (n+1) (Z.of_N b+128*z) d.
  Proof.
    intros L B. unfold result,shift.
    assert (F:2^63=base (9-n)*base n).
    { unfold base. rewrite <-N.pow_add_r. replace (9-n+n) with 9 by lia. reflexivity. }
    replace (10-(n+1)) with (9-n) by lia. replace (10-n) with (9-n+1) by lia.
    rewrite digit,succ,succ,F,(N.mul_assoc b (base (9-n)) (base n)),N.div_add_l,N.Div0.div_div by
      (try exact B;pose proof (pos n);lia).
    ring.
  Qed.
  Lemma no_bits z d : result 0 z d=d.
  Proof.
    unfold result,repr. change (base 0) with 1. rewrite Z.mod_1_r,N.div_1_r. reflexivity.
  Qed.
  Lemma whole z d : d<2^70 -> result 10 z d=repr (2^70) z.
  Proof.
    intro B. unfold result. change (base 10) with (2^70).
    change (base (10-10)) with 1. now rewrite (N.div_small d _ B),N.mul_1_r,N.add_0_r.
  Qed.

  Lemma narrow n m z : 0<n -> 0<m ->
    repr (n*m) z mod n = repr n z.
  Proof.
    intros L M. apply N2Z.inj. rewrite N2Z.inj_mod,!repr_spec by nia.
    pose proof (Z.div_mod z (Z.of_N (n*m)) ltac:(nia)) as E.
    remember (Z.of_N (n*m)) as t.
    replace (z mod t)%Z with (z + (-(z/t)*Z.of_N m)*Z.of_N n)%Z by
      (subst t;rewrite N2Z.inj_mul in *;nia).
    apply Z.mod_add;lia.
  Qed.
  Definition acc (s:file) := s HighGroup*2^64 + s Y.
  Definition high b := field 1 6 b.
  Definition low (s:file) b :=
    field 0 1 b*2^63 + (s HighGroup*2^57 + field 7 57 (s Y)).
  Definition neg b := 64 <=? b.
  Definition sign s := truth (field 5 1 (s HighGroup)).
  Lemma range s : Machine.backed s -> acc s<2^70.
  Proof.
    intro B. pose proof (Machine.bound _ B HighGroup) as H.
    pose proof (Machine.bound _ B Y) as L.
    change (s HighGroup<64) in H. change (s Y < 2^64) in L.
    unfold acc. lia.
  Qed.
  Lemma word s z : Machine.backed s -> acc s=repr (2^70) z ->
    s Y=repr (2^64) z /\ clip 32 (s Y)=repr (2^32) z.
  Proof.
    intros B E. pose proof (Machine.bound _ B Y) as L.
    change (s Y < 2^64) in L.
    assert (R:s Y=repr (2^64) z).
    { rewrite <-(narrow (2^64) 64 z ltac:(lia) ltac:(lia)).
      change (2^64*64) with (2^70). rewrite <-E.
      unfold acc. rewrite N.add_comm,N.Div0.mod_add. symmetry. now apply N.mod_small. }
    split;[exact R|]. rewrite R. change (repr (2^32*2^32) z mod 2^32=repr (2^32) z).
    apply narrow;lia.
  Qed.
  Lemma joined s t b :
    Machine.backed s -> b<128 -> t HighGroup=high b -> t Y=low s b ->
    acc t=shift (acc s) b /\ sign t=neg b.
  Proof.
    intros B L H Y0. pose proof (Machine.bound _ B Y) as K.
    change (s Y < 2^64) in K.
    assert (U:high b=b/2).
    { change ((b/2) mod 64=b/2). apply N.mod_small. apply N.Div0.div_lt_upper_bound. lia. }
    rewrite U in H. split.
    - unfold acc,shift. rewrite H,Y0. unfold low.
      change (field 0 1 b) with ((b/1) mod 2). rewrite N.div_1_r.
      change (field 7 57 (s Y)) with ((s Y/128) mod 2^57).
      rewrite N.mod_small with (a:=s Y/128) by
        (apply N.Div0.div_lt_upper_bound;exact K).
      replace (s HighGroup*2^64) with (s HighGroup*2^57*128) by (rewrite <-N.mul_assoc;reflexivity).
      rewrite N.div_add_l by lia.
      pose proof (N.div_mod b 2 ltac:(lia)). lia.
    - unfold sign. rewrite H.
      change (truth ((b/2/32) mod 2) = (64 <=? b)).
      rewrite N.Div0.div_div. change (2*32) with 64.
      rewrite N.mod_small by (apply N.Div0.div_lt_upper_bound;lia).
      unfold truth. apply Bool.eq_true_iff_eq. rewrite negb_true_iff,N.eqb_neq,N.leb_le.
      rewrite N.div_small_iff by lia. lia.
  Qed.

  Definition signed op := (op =? 65) || (op =? 66).
  Definition budget op := if op =? 66 then 10 else 5.
  Definition extension (sg:bool) := if sg then 127 else 0.
  Definition upper (sg:bool) : Z := if sg then (-1)%Z else 0%Z.
  Lemma fill n d sg : n<10 ->
    result n (upper sg) (shift d (extension sg))=result (n+1) (upper sg) d.
  Proof.
    intro L. rewrite combine;[now destruct sg|exact L|destruct sg;compute;reflexivity].
  Qed.
  Lemma last n d sg b : n<10 -> b<128 ->
    result n (upper (sg && neg b)) (shift d b)=result (n+1)
      (if sg && (64 <=? b) then (Z.of_N b-128)%Z else Z.of_N b) d.
  Proof.
    intros L B. rewrite combine by assumption.
    unfold neg. destruct (_ && _);unfold upper;f_equal;lia.
  Qed.
End LebDigits.
