(* SPDX-License-Identifier: Apache-2.0 *)
(* The guard accumulates an address at the high end of a shift
   register, a write at the low end, and drains a read by bytes. *)
From WAFER Require Export Protection.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Words Peripheral PhysicalState Transactions.
Module GuardShift.
  Local Open Scope N_scope.
  Definition clean:=Forall (fun x=>x<256).
  Definition place bs := unpack bs * 256^N.of_nat (4-length bs).
  Definition shift (a b:N) := a/256 + b*2^24.
  Definition load (x b:N) i := N.lor x (N.shiftl b (8*N.of_nat i)).
  Lemma bound bs : clean bs -> unpack bs < 256^N.of_nat (length bs).
  Proof.
    induction 1 as [|b bs A B C];[reflexivity|].
    cbn [unpack length]. rewrite Nat2N.inj_succ,N.pow_succ_r' by lia. lia.
  Qed.
  Lemma join xs ys : unpack (xs++ys)=unpack xs+unpack ys*256^N.of_nat (length xs).
  Proof.
    induction xs as [|x xs IH];cbn [length app unpack];[change (unpack ys=0+unpack ys*1);lia|].
    rewrite Nat2N.inj_succ,N.pow_succ_r',IH by lia. ring.
  Qed.
  Lemma append bs b : unpack (bs++[b])=unpack bs+ b*256^N.of_nat (length bs).
  Proof. rewrite join. cbn [unpack]. f_equal. f_equal. lia. Qed.
  Lemma shifted bs b : (length bs<4)%nat -> shift (place bs) b=place (bs++[b]).
  Proof.
    unfold shift,place. rewrite app_length,append. cbn [length].
    intro B. destruct (length bs) as [|[|[|[|k]]]];try lia;
      repeat match goal with |- context [256^?i]=>
        let k:=eval vm_compute in (256^i) in change (256^i) with k end;
      change (2^24) with 16777216.
    all: match goal with |- context [?a * ?b / 256] =>
      let k:=eval vm_compute in (b / 256) in change (a* b) with (a*(k*256));
      rewrite N.mul_assoc,N.div_mul by discriminate;ring end.
  Qed.
  Lemma finish bs : length bs=4%nat -> place bs=unpack bs.
  Proof. intros H. unfold place. rewrite H. apply N.mul_1_r. Qed.
  Lemma load_ok bs b : clean bs -> load (unpack bs) b (length bs)=unpack (bs++[b]).
  Proof.
    intro H. unfold load. rewrite append.
    pose proof (bound _ H) as B. change 256 with (2^8) in *. rewrite <-N.pow_mul_r in *.
    set (k:=8*N.of_nat (length bs)) in *.
    assert (E:N.land (unpack bs) (N.shiftl b k)=0).
    { apply N.bits_inj. intro i. rewrite N.land_spec,N.bits_0.
      destruct (N.lt_ge_cases i k).
      - rewrite N.shiftl_spec_low by assumption. apply andb_false_r.
      - rewrite <-(N.mod_small _ _ B),N.mod_pow2_bits_high by assumption. reflexivity. }
    now rewrite <-N.lxor_lor,<-N.add_nocarry_lxor,N.shiftl_mul_pow2 by assumption.
  Qed.
  Lemma add_clean bs b : clean bs -> b<256 -> clean (bs++[b]).
  Proof. intros H E. apply Forall_app. split;auto. Qed.
  Lemma first n v : (n<=8)%nat -> Wire.le n (v mod 2^64)=Wire.le n v.
  Proof.
    assert (B:forall n k v,(n<=k)%nat -> Wire.le n (v mod 256^N.of_nat k)=Wire.le n v).
    { clear n v. induction n as [|n IH];intros [|k] v L;try reflexivity;try lia.
      rewrite !Packet.le_cons,Nat2N.inj_succ,N.pow_succ_r',N.Div0.mod_mul_r,
        N.mul_comm,N.Div0.mod_add,N.div_add by discriminate.
      rewrite N.Div0.mod_mod,N.div_small by (apply N.mod_lt;discriminate).
      apply f_equal. rewrite N.add_0_l. apply IH. lia. }
    exact (B n 8%nat v).
  Qed.
  Theorem length_ok h : (bytes h<=8)%nat /\ (0<bytes h)%nat.
  Proof.
    unfold bytes,field,clip. pose proof (N.mod_lt (h/modulus 4) (modulus 3)
      ltac:(discriminate)) as B. change (modulus 3) with 8 in *. generalize dependent ((h / modulus 4) mod 8). lia.
  Qed.
End GuardShift.
