(* SPDX-License-Identifier: Apache-2.0 *)
(* Relate WasmCert's MSB-first Boolean lists to the live upper or
   lower portion of the shift register. *)
From WAFER Require Export ShiftClock.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations WasmWord PermutationBits.
Module ScanBits.
  Local Open Scope Z_scope.
  Definition member i xs :=
    @ssrbool.in_mem (eqtype.Equality.sort common.Z_eqType) i
      (@ssrbool.mem _ (seq.seq_predType common.Z_eqType) xs).
  Lemma cons i j xs :
    member i (j::xs)=((i =? j) || member i xs).
  Proof.
    unfold member. rewrite seq.in_cons. f_equal.
    destruct (@eqtype.eqP common.Z_eqType i j) as [E|E];symmetry;
      [apply Z.eqb_eq|apply Z.eqb_neq];exact E.
  Qed.
  Lemma before n x j i :
    i<j -> member i (Zbits.Z_one_bits n x j)=false.
  Proof.
    revert x j. induction n as [|n IH];intros x j E;[reflexivity|].
    cbn [Zbits.Z_one_bits]. destruct (Z.odd x);rewrite ?cons,IH by lia;
      [destruct (Z.eqb_spec i j);[lia|reflexivity]|reflexivity].
  Qed.
  Lemma indices n x j i :
    j<=i<j+Z.of_nat n ->
    member i (Zbits.Z_one_bits n x j)=Z.testbit x (i-j).
  Proof.
    revert x j. induction n as [|n IH];intros x j E;[lia|].
    cbn [Zbits.Z_one_bits]. destruct (Z.eq_dec i j) as [->|N].
    - rewrite Z.sub_diag,Z.bit0_odd. destruct (Z.odd x).
      + rewrite cons,Z.eqb_refl. reflexivity.
      + apply before;lia.
    - assert (D:member i (Zbits.Z_one_bits n (Z.div2 x) (j+1))=Z.testbit x (i-j)).
      { rewrite IH by lia. rewrite Z.div2_div. change 2 with (2^1).
        rewrite Z.div_pow2_bits by lia. f_equal;lia. }
      destruct (Z.odd x);[rewrite cons,D,(proj2 (Z.eqb_neq _ _) N);reflexivity|exact D].
  Qed.
  Lemma sub n m : ssrnat.subn n m=(n-m)%nat.
  Proof. reflexivity. Qed.

  Inductive kind := Leading | Trailing | Population.
  Definition high k := match k with Leading=>true|_=>false end.
  Definition digits (w:bool) : int w -> list bool :=
    match w as b return int b->list bool with
    | true=>W64.convert_to_bits | false=>W32.convert_to_bits end.
  Definition stream w k a :=
    if high k then digits w a else seq.rev (digits w a).
  Lemma size w x : Z.of_nat (seq.size (digits w x))=width w.
  Proof.
    destruct w;cbn [digits];[rewrite W64.convert_to_bits_size|rewrite W32.convert_to_bits_size];reflexivity.
  Qed.
  Local Opaque Zbits.Z_one_bits ssrbool.in_mem.
  Lemma digit w x i :
    (i<seq.size (digits w x))%nat ->
    seq.nth false (digits w x) i=view (raw w x) (width w - Z.of_nat i-1).
  Proof.
    intro B. pose proof (size w x) as K. unfold view.
    assert (L:forall n a,(i<n)%nat ->
      member (Z.of_nat (ssrnat.subn (ssrnat.subn n i) 1)) (Zbits.Z_one_bits n a 0)=
      Z.testbit a (Z.of_nat n-Z.of_nat i-1)).
    { intros n a E. rewrite (sub n i),sub. rewrite indices by lia. f_equal;lia. }
    destruct w;cbn [digits] in *.
    - rewrite W64.convert_to_bits_size in B. rewrite W64.convert_to_bits_nth,raw64
        by (apply (ssrbool.introT ssrnat.ltP);exact B). exact (L W64.wordsize (W64.intval x) B).
    - rewrite W32.convert_to_bits_size in B. rewrite W32.convert_to_bits_nth,raw32
        by (apply (ssrbool.introT ssrnat.ltP);exact B). exact (L W32.wordsize (W32.intval x) B).
  Qed.
  Definition index w k i := if high k then width w - Z.of_nat i-1 else Z.of_nat i.
  Definition live w k xs a :=
    Z.of_nat (seq.size xs)<=width w /\
    forall i,(i<seq.size xs)%nat -> seq.nth false xs i=view a (index w k i).
  Lemma full w k a :
    Z.of_nat (seq.size (stream w k a))=width w /\ live w k (stream w k a) (raw w a).
  Proof.
    unfold stream,live,index. pose proof (size w a) as K.
    destruct (high k).
    - split;[exact K|]. split;[lia|]. exact (digit w a).
    - rewrite seq.size_rev. split;[exact K|]. split;[lia|].
      intros i E. rewrite seq.nth_rev by (apply (ssrbool.introT ssrnat.ltP);exact E).
      rewrite sub,digit by lia. f_equal;lia.
  Qed.

  Definition peek w k a := view a (index w k 0).
  Definition shift k a :=
    if high k then ((a*2) mod 2^64)%N else (a/2)%N.
  Lemma observation w k b xs a :
    live w k (b::xs) a -> b=peek w k a.
  Proof.
    intros [_ L]. exact (L O ltac:(change (0<S (seq.size xs))%nat;lia)).
  Qed.
  Lemma next w k b xs a :
    live w k (b::xs) a -> live w k xs (shift k a).
  Proof.
    intros [B L]. change (Z.of_nat (S (seq.size xs))<=width w) in B.
    split;[lia|]. intros i E.
    specialize (L (S i) ltac:(change (S i<S (seq.size xs))%nat;lia)).
    change (seq.nth false xs i=view a (index w k (S i))) in L. rewrite L.
    unfold index,shift. destruct (high k).
    - assert (K:((a*2) mod 2^64)%N=push_left a false).
      { unfold push_left. rewrite Stages.shift. now rewrite N.add_0_r. }
      pose proof (positive w).
      rewrite K,shift_left by lia.
      destruct (Z.eqb_spec (width w-Z.of_nat i-1) 0);[lia|]. f_equal;lia.
    - unfold view. rewrite N2Z.inj_div. change (Z.of_N 2) with (2^1).
      rewrite Z.div_pow2_bits by lia. f_equal;lia.
  Qed.
  Definition is_one := fun b => @eqtype.eq_op eqtype.bool_eqType b true.
  Definition count k xs :=
    match k with Population=>seq.count is_one xs|_=>seq.find is_one xs end.
  Definition stop k (b:bool) := match k with Population=>false|_=>b end.
  Definition hit k (b:bool) := match k with Population=>b|_=>true end.
  Lemma base k : count k []=O.
  Proof. destruct k;reflexivity. Qed.
  Lemma done_ k b xs : stop k b=true -> count k (b::xs)=O.
  Proof. destruct k,b;intros;try discriminate;reflexivity. Qed.
  Lemma carry k b xs : stop k b=false ->
    count k (b::xs)=(if hit k b then S (count k xs) else count k xs).
  Proof. destruct k,b;intros;try discriminate;reflexivity. Qed.
  Lemma bound k xs : (count k xs<=seq.size xs)%nat.
  Proof.
    induction xs as [|b xs IH];[rewrite base;lia|].
    change (count k (b::xs)<=S (seq.size xs))%nat.
    destruct (stop k b) eqn:E;[rewrite (done_ _ _ _ E);lia|].
    rewrite (carry _ _ _ E). destruct (hit k b);lia.
  Qed.
  Definition code k := Unop_i
    (match k with Leading=>UOI_clz|Trailing=>UOI_ctz|Population=>UOI_popcnt end).
  Lemma operation w k a :
    app_unop (code k) (val w a)=pack w (Z.of_nat (count k (stream w k a))).
  Proof.
    destruct w,k;try reflexivity;cbn [count stream high digits];
      rewrite seq.count_rev;reflexivity.
  Qed.
End ScanBits.
