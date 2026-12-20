(* SPDX-License-Identifier: Apache-2.0 *)
(* Arithmetic for executable checks of large indexed heaps. The
   abstract memory uses natural numbers. Every array index and charge
   is interpreted without modular wraparound. *)
From Sable Require Export TreeHeap.
From Coq Require Import List NArith ZArith PeanoNat Bool Lia Uint63.
From Coq Require PArray.
Import ListNotations.
Module ArenaWord.
  Local Open Scope nat_scope.
  Definition num i:=Z.to_nat (Uint63.to_Z i).
  Definition word n:=Uint63.of_Z (Z.of_nat n).
  Definition natural i:=Z.to_N (Uint63.to_Z i).
  Definition high:=Z.to_nat Uint63.wB.
  Lemma pos x:(0<=Uint63.to_Z x)%Z.
  Proof. exact (proj1 (Uint63.to_Z_bounded x)). Qed.
  Lemma inside x:num x<high.
  Proof.
    unfold num,high. pose proof (to_Z_bounded x). lia.
  Qed.
  Lemma before n:n<high <-> (Z.of_nat n<Uint63.wB)%Z.
  Proof.
    unfold high. pose proof (Uint63.to_Z_bounded 0). lia.
  Qed.
  Lemma of_num x:word (num x)=x.
  Proof. unfold word,num. now rewrite Z2Nat.id,of_to_Z by apply pos. Qed.
  Lemma num_of n:n<high -> num (word n)=n.
  Proof.
    rewrite before. intro K. unfold word,num. rewrite of_Z_spec,Z.mod_small by lia. lia.
  Qed.
  Lemma via x:N.to_nat (natural x)=num x.
  Proof. unfold natural,num. now rewrite Z_N_nat. Qed.
  Lemma unique x y:num x=num y -> x=y.
  Proof. intro K. now rewrite <-(of_num x),K,of_num. Qed.
  Lemma zero:num 0=0.
  Proof. reflexivity. Qed.
  Lemma one:num 1=1.
  Proof. reflexivity. Qed.
  Lemma num_eqb x y:(x=?y)%uint63=Nat.eqb (num x) (num y).
  Proof.
    destruct (Nat.eqb_spec (num x) (num y)) as [H|H].
    - now apply Uint63.eqb_spec,unique.
    - destruct (x=?y)%uint63 eqn:E;[|reflexivity].
      apply Uint63.eqb_spec in E. congruence.
  Qed.
  Lemma num_lt x y:(x<?y)%uint63=true <-> num x<num y.
  Proof. unfold num. rewrite ltb_spec. pose proof (pos x). pose proof (pos y). lia. Qed.
  Lemma num_le x y:(x<=?y)%uint63=true <-> num x<=num y.
  Proof. unfold num. rewrite leb_spec. pose proof (pos x). pose proof (pos y). lia. Qed.
  Lemma plus x y:num x+num y<high -> num (x+y)%uint63=num x+num y.
  Proof.
    rewrite before. unfold num. rewrite add_spec. pose proof (pos x). pose proof (pos y).
    intro B. rewrite Z.mod_small by lia. lia.
  Qed.
  Lemma minus x y:num y<=num x -> num (x-y)%uint63=num x-num y.
  Proof.
    unfold num. rewrite sub_spec. pose proof (to_Z_bounded x). pose proof (pos y).
    intro B. rewrite Z.mod_small by lia. lia.
  Qed.
  Lemma sub1 x:0<num x -> S (num (x-1)%uint63)=num x.
  Proof. intro H. rewrite minus by (rewrite one;lia). rewrite one. lia. Qed.
  Lemma inc x:S (num x)<high -> num (x+1)%uint63=S (num x).
  Proof. intro H. rewrite plus,one;[lia|rewrite one;lia]. Qed.
  Lemma less x y:num x<num y -> num (x+1)%uint63=S (num x).
  Proof. intro L. apply inc. pose proof (inside y). lia. Qed.
  Lemma same_nat x: N.of_nat (num x)=natural x.
  Proof. now rewrite <-via,N2Nat.id. Qed.
  Lemma unsigned x:Z.of_N (natural x)=to_Z x.
  Proof. unfold natural. rewrite Z2N.id by apply pos. reflexivity. Qed.
  (* The collector tests a fixed 2^16 boundary. The bitwise contract
     already used for Wasm instructions suffices for this test. *)
  Lemma low16 x:natural (x land 65535)%uint63=(natural x mod 65536)%N.
  Proof.
    apply N2Z.inj. rewrite N2Z.inj_mod,!unsigned,Uint63.land_spec'.
    change (Z.land (to_Z x) (Z.ones 16) = (to_Z x mod 2^16)%Z).
    apply Z.land_ones. discriminate.
  Qed.
  Lemma boolean x y:(x=?y)%uint63=(natural x=?natural y)%N.
  Proof. rewrite num_eqb,<- !via. destruct (Nat.eqb_spec (N.to_nat (natural x)) (N.to_nat (natural y))),(N.eqb_spec (natural x) (natural y));try reflexivity;lia. Qed.
  Module A:=Coq.Array.PArray.
  Polymorphic Lemma make {T:Type} n (v:T):(n<=?A.max_length)%uint63=true ->
    A.length (A.make n v)=n.
  Proof. intro H. now rewrite A.length_make,H. Qed.
  Polymorphic Lemma read_write {T:Type} (a:A.array T) i (x:T) j:
    num i<num (A.length a) ->
    A.get (A.set a i x) j=if Nat.eqb (num j) (num i) then x else A.get a j.
  Proof.
    intro B. destruct (Nat.eqb_spec (num j) (num i)) as [E|E].
    - apply unique in E. subst j. apply A.get_set_same,num_lt,B.
    - apply A.get_set_other. congruence.
  Qed.
End ArenaWord.
