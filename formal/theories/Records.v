(* SPDX-License-Identifier: Apache-2.0 *)
(* The 64-bit record formats on the external bus. *)
From WAFER Require Export ObjectPort.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine.
Module Records.
  Local Open Scope N_scope.
  Definition pair a b := b*2^32+a.
  Definition triple a b c := pair a (c*65536+ b).
  Definition label pc h loop arity := triple pc h (flag arity*2+flag loop).
  Definition frame pc fp arity bp := triple pc fp (bp*2+flag arity).
  Definition desc pc nargs nlocals result := triple pc nargs (flag result*32768+nlocals).
  Definition null := (2^32-1)%N.
  Lemma one b : flag b<2.
  Proof. destruct b;reflexivity. Qed.
  Lemma cap a b : a<2^32 -> b<2^32 -> pair a b<2^64.
  Proof. unfold pair;lia. Qed.
  Lemma split_pair a b :
    a<2^32 -> b<2^32 ->
    field 0 32 (pair a b)=a /\ field 32 32 (pair a b)=b.
  Proof.
    intros X Y0. rewrite NumWords.low. unfold field,clip.
    change (modulus 32) with (2^32). unfold pair. split.
    - symmetry. apply N.mod_unique with b;lia.
    - replace ((b*2^32+a)/2^32) with b by (apply N.div_unique with a;lia). now apply N.mod_small.
  Qed.
  Lemma index a b c :
    a<2^32 -> b<65536 -> c<65536 ->
    triple a b c<2^64 /\
    field 0 32 (triple a b c)=a /\ field 32 16 (triple a b c)=b /\
    triple a b c/2^48=c.
  Proof.
    intros A0 B0 C0. unfold triple. split;[apply cap;lia|].
    split;[apply split_pair;lia|]. unfold pair. split.
    - change ((((c*65536+ b)*2^32+a)/2^32) mod 65536=b).
      replace (((c*65536+ b)*2^32+a)/2^32) with (c*65536+ b) by
        (apply N.div_unique with a;lia). symmetry. apply N.mod_unique with c;lia.
    - symmetry. apply N.div_unique with (b*2^32+a);lia.
  Qed.
  Lemma low a b c :
    a<2^32 -> b<65536 -> c<65536 ->
    field 48 1 (triple a b c)=c mod 2 /\
    field 49 15 (triple a b c)=c/2 /\
    field 48 15 (triple a b c)=c mod 32768 /\
    field 63 1 (triple a b c)=c/32768.
  Proof.
    intros X Y0 L. pose proof (proj2 (proj2 (proj2 (index _ _ _ X Y0 L)))) as K.
    change ((triple a b c/2^48) mod 2=c mod 2 /\
      (triple a b c/(2^48*2)) mod 32768=c/2 /\
      (triple a b c/2^48) mod 32768=c mod 32768 /\
      (triple a b c/(2^48*32768)) mod 2=c/32768).
    rewrite <-!N.Div0.div_div,K. repeat split;apply N.mod_small;
      apply N.Div0.div_lt_upper_bound;lia.
  Qed.
  Lemma labels pc h loop arity :
    pc<2^32 -> h<65536 ->
    let v:=label pc h loop arity in
    v<2^64 /\ field 0 32 v=pc /\ field 32 16 v=h /\
    field 48 1 v=flag loop /\ field 49 1 v=flag arity.
  Proof.
    intros X Y0 v. pose proof (one loop). pose proof (one arity).
    assert (C0:flag arity*2+flag loop<65536) by lia.
    destruct (index _ _ _ X Y0 C0) as [A0 [B0 [K G]]].
    split;[exact A0|]. split;[exact B0|]. split;[exact K|].
    change ((v/2^48) mod 2=flag loop /\ (v/(2^48*2)) mod 2=flag arity).
    unfold v,label. rewrite <-N.Div0.div_div,G. destruct arity,loop;split;reflexivity.
  Qed.

  Lemma frames pc fp arity bp :
    pc<2^32 -> fp<65536 -> bp<32768 ->
    let v:=frame pc fp arity bp in
    v<2^64 /\ field 0 32 v=pc /\ field 32 16 v=fp /\
    field 48 1 v=flag arity /\ field 49 15 v=bp.
  Proof.
    intros X Y0 L v. pose proof (one arity).
    assert (C0:bp*2+flag arity<65536) by lia.
    destruct (index _ _ _ X Y0 C0) as [A0 [B0 [K G]]].
    destruct (low _ _ _ X Y0 C0) as [V [W _]].
    split;[exact A0|]. split;[exact B0|]. split;[exact K|].
    unfold v,frame. rewrite V,W. split;[symmetry;apply N.mod_unique with bp|
      symmetry;apply N.div_unique with (flag arity)];lia.
  Qed.
  Lemma descriptor pc nargs nlocals result :
    pc<2^32 -> nargs<65536 -> nlocals<32768 ->
    let v:=desc pc nargs nlocals result in
    v<2^64 /\ field 0 32 v=pc /\ field 32 16 v=nargs /\
    field 48 15 v=nlocals /\ field 63 1 v=flag result.
  Proof.
    intros X Y0 L v. pose proof (one result).
    assert (C0:flag result*32768+nlocals<65536) by lia.
    destruct (index _ _ _ X Y0 C0) as [A0 [B0 [K G]]].
    destruct (low _ _ _ X Y0 C0) as [_ [_ [V W]]].
    split;[exact A0|]. split;[exact B0|]. split;[exact K|].
    unfold v,desc. rewrite V,W. split;[symmetry;apply N.mod_unique with (flag result)|
      symmetry;apply N.div_unique with nlocals];lia.
  Qed.

  Lemma control s : backed s -> s CP<32768 /\ s BP<32768.
  Proof. intro B. split;[exact (bound _ B CP)|exact (bound _ B BP)]. Qed.
  Lemma values s : backed s -> s SP<65536 /\ s FP<65536.
  Proof. intro B. split;[exact (bound _ B SP)|exact (bound _ B FP)]. Qed.
  Lemma pc s : backed s -> s PC<2^32.
  Proof. intro B. exact (bound _ B PC). Qed.
  Lemma address rom a : CodePort.valid rom a -> Reader.pc a<2^32.
  Proof. intros [L U _]. lia. Qed.
  Lemma dec n a b : a<modulus n -> b<=a -> clip n (modulus n+a - b)=a - b.
  Proof.
    intros X Y0. unfold clip. symmetry. apply N.mod_unique with 1;lia.
  Qed.
  Lemma small n a : a<modulus n -> field 0 n a=a.
  Proof. rewrite NumWords.low. apply N.mod_small. Qed.
  Lemma valid_flag x : x<2 -> 1-x=flag (negb (truth x)).
  Proof. intro H. destruct x as [|[p|p|]];try lia;reflexivity. Qed.
End Records.
