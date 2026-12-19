(* SPDX-License-Identifier: Apache-2.0 *)
(* Signed 13-bit exponents, including exact wrap and sign extension. *)
From Sable Require Export FloatSpecial Stages.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue.
Module Exponent.
  Local Open Scope N_scope.
  Lemma last n (bs:Vect.bits (S n)) :
    flag (Bits.msb bs)=Bits.to_N bs/modulus n.
  Proof.
    induction n as [|n IH].
    - rewrite limb. pose proof (Bits.to_N_bounded (vect_tl bs)).
      change (Bits.to_N (vect_tl bs)<1) in H.
      change (modulus 0) with 1. rewrite N.div_1_r. change (Bits.msb bs) with (vect_hd bs). lia.
    - change (Bits.msb bs) with (Bits.msb (vect_tl bs)).
      rewrite IH,successor,<-N.Div0.div_div.
      replace (Bits.to_N bs/2) with (Bits.to_N (vect_tl bs));[reflexivity|].
      apply N.div_unique with (flag (vect_hd bs));[apply flag_bound|apply limb].
  Qed.
  Definition enc e:=LebDigits.repr 8192 e.
  Definition valid e:=(-4096<=e<4096)%Z.
  Lemma raw e : Z.of_N (enc e)=(e mod 8192)%Z.
  Proof. apply LebDigits.repr_spec. reflexivity. Qed.
  Lemma bounded e : enc e<8192.
  Proof. pose proof (raw e). pose proof (Z.mod_pos_bound e 8192 ltac:(lia)). lia. Qed.
  Lemma formula e : valid e ->
    Z.of_N (enc e)=(if (e <? 0)%Z then 8192+e else e)%Z.
  Proof.
    intro H. unfold valid in H. rewrite raw.
    destruct (Z.ltb_spec e 0);[symmetry;apply Z.mod_unique with (-1)%Z;[left;lia|lia]|
      apply Z.mod_small;lia].
  Qed.
  Lemma high e : valid e -> enc e/4096=flag (e <? 0)%Z.
  Proof.
    intro H. pose proof (formula e H) as V. destruct (Z.ltb_spec e 0);
      cbn [flag];unfold valid in H.
    - symmetry. apply N.div_unique with (enc e-4096);lia.
    - apply N.div_small;lia.
  Qed.
  Lemma sign e : valid e -> field 12 1 (enc e)=flag (e <? 0)%Z.
  Proof.
    intro H. change (enc e/4096 mod 2=flag (e <? 0)%Z).
    rewrite (high _ H). apply N.mod_small,flag_bound.
  Qed.
  Lemma signed e : valid e -> Words.signed 13 (enc e)=e.
  Proof.
    intro H. pose proof (formula e H) as V. pose proof (last 12 (Bits.of_N 13 (enc e))) as L.
    assert (G:Bits.to_N (Bits.of_N 13 (enc e))=enc e)
      by (rewrite Bits.to_N_of_N_mod;apply N.mod_small,bounded).
    rewrite G in L. change (modulus 12) with 4096 in L. rewrite (high _ H) in L.
    unfold Words.signed,Bits.to_2cZ. rewrite Bits.to_N_neg,G.
    change (2^N.of_nat 13) with 8192.
    destruct (Bits.msb (Bits.of_N 13 (enc e))), (Z.ltb_spec e 0);try discriminate.
    - destruct (8192-1-enc e) eqn:E;lia.
    - destruct (enc e);lia.
  Qed.

  Lemma residue a : a mod 8192=enc (Z.of_N a).
  Proof. apply N2Z.inj. now rewrite raw,N2Z.inj_mod. Qed.
  Lemma add e d : clip 13 (enc e+enc d)=enc (e+d).
  Proof.
    apply N2Z.inj. change (modulus 13) with 8192.
    unfold clip. change (modulus 13) with 8192.
    rewrite N2Z.inj_mod,N2Z.inj_add,!raw. symmetry. apply Z.add_mod. lia.
  Qed.
  Lemma sub e d : clip 13 (modulus 13+enc e-enc d)=enc (e-d).
  Proof.
    apply N2Z.inj. unfold clip. change (modulus 13) with 8192.
    rewrite N2Z.inj_mod,N2Z.inj_sub by (pose proof (bounded d);lia).
    rewrite N2Z.inj_add,!raw. change (Z.of_N 8192) with 8192%Z.
    replace (8192+e mod 8192-d mod 8192)%Z with
      (e mod 8192-d mod 8192+1*8192)%Z by lia.
    rewrite Z.mod_add by lia. symmetry. apply Zminus_mod.
  Qed.
  Lemma inc e : clip 13 (enc e+1)=enc (e+1).
  Proof. exact (add e 1). Qed.
  Lemma dec e : clip 13 (modulus 13+enc e-1)=enc (e-1).
  Proof. exact (sub e 1). Qed.
  Lemma nonnegative n : (0<=n<8192)%Z -> enc n=Z.to_N n.
  Proof. intro B0. unfold enc,LebDigits.repr. rewrite Z.mod_small;[reflexivity|exact B0]. Qed.
  Lemma zero e : valid e -> (enc e =? 0)=(e =? 0)%Z.
  Proof.
    intro H. pose proof (formula e H). unfold valid in H.
    destruct (Z.ltb_spec e 0),(N.eqb_spec (enc e) 0),(Z.eqb_spec e 0);try reflexivity;lia.
  Qed.
  Lemma low e : valid e -> field 0 1 (enc e)=flag (Z.odd e).
  Proof.
    intro H. rewrite NumWords.low.
    change (enc e mod 2=flag (Z.odd e)). apply N2Z.inj.
    rewrite N2Z.inj_mod,(formula e H). change (Z.of_N 2) with 2%Z.
    replace (8192+e)%Z with (e+4096*2)%Z by lia.
    destruct (e <? 0)%Z;try rewrite Z.mod_add by lia;
    rewrite Zmod_odd;destruct (Z.odd e);reflexivity.
  Qed.

  Lemma sar e : valid e ->
    field 12 1 (enc e)*4096+field 1 12 (enc e)=enc (e/2).
  Proof.
    intro H. rewrite (sign _ H). change (field 1 12 (enc e)) with (enc e/2 mod 4096).
    rewrite N.mod_small by (apply N.Div0.div_lt_upper_bound;exact (bounded _)).
    apply N2Z.inj. rewrite N2Z.inj_add,N2Z.inj_mul,N2Z.inj_div,(formula _ H).
    unfold valid in H. pose proof (Z.div_mod e 2 ltac:(lia)) as U.
    pose proof (Z.mod_pos_bound e 2 ltac:(lia)) as P.
    rewrite (formula (e/2) ltac:(unfold valid;lia)).
    change (Z.of_N 2) with 2%Z. change (Z.of_N 4096) with 4096%Z.
    destruct (Z.ltb_spec e 0),(Z.ltb_spec (e/2) 0);cbn [flag Z.of_N];
      try replace (8192+e)%Z with (e+4096*2)%Z by lia;try rewrite Z.div_add by lia;lia.
  Qed.
End Exponent.
