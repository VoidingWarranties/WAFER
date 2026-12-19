(* SPDX-License-Identifier: Apache-2.0 *)
(* Width-indexed signed and unsigned productions. The last signed byte
   may include any number of copies of its sign bit, even when a
   shorter representation of the same value exists. *)
From Sable Require Export Consumption.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Reader.
Import Consumption.
Module LebGrammar.
  Local Open Scope N_scope.
  Definition count w:=N.to_nat ((w+6)/7).
  Definition digit signed b :=
    if signed && (64 <=? b) then (Z.of_N b-128)%Z else Z.of_N b.
  Definition proper (signed:bool) w b :=
    b<128 /\
    if signed then
      let d:=(2^Z.of_N (N.pred w))%Z in
      (b<64 /\ (Z.of_N b<d)%Z) \/ (64<=b /\ (128-d<=Z.of_N b)%Z)
    else (Z.of_N b<2^Z.of_N w)%Z.
  Inductive integer (signed:bool) : N -> cursor -> Z -> cursor -> Prop :=
    | last w a b c :
        byte a=Some (b,c) -> proper signed w b ->
        integer signed w a (digit signed b) c
    | more w a b c z t :
        7<w -> byte a=Some (b,c) -> 128<=b ->
        integer signed (w-7) c z t ->
        integer signed w a (Z.of_N (b-128)+128*z)%Z t.
  Lemma terminal signed w b : b<128 ->
    (bounded signed w (digit signed b)=true <-> proper signed w b).
  Proof.
    intro L. unfold bounded,digit,proper. destruct signed.
    - cbn [andb]. pose proof (Z.pow_pos_nonneg 2 (Z.of_N (N.pred w)) ltac:(lia) ltac:(lia)).
      rewrite andb_true_iff,Z.leb_le,Z.ltb_lt.
      destruct (N.leb_spec0 64 b);lia.
    - cbn [andb]. rewrite andb_true_iff,Z.leb_le,Z.ltb_lt. lia.
  Qed.
  Lemma factor (signed:bool) w : 7<w ->
    (2^Z.of_N (if signed then N.pred w else w)=
     128*2^Z.of_N (if signed then N.pred (w-7) else w-7))%Z.
  Proof.
    intro L. replace (Z.of_N (if signed then N.pred w else w))
      with (7+Z.of_N (if signed then N.pred (w-7) else w-7))%Z by (destruct signed;lia).
    rewrite Z.pow_add_r by lia. reflexivity.
  Qed.
  Lemma peel signed w b z : 7<w -> 128<=b<256 ->
    (bounded signed w (Z.of_N (b-128)+128*z)=true <-> bounded signed (w-7) z=true).
  Proof.
    intros L H. unfold bounded. rewrite (factor signed w L).
    rewrite !andb_true_iff,!Z.leb_le,!Z.ltb_lt. destruct signed;lia.
  Qed.
  Lemma room w : 0<w -> (0<count w)%nat.
  Proof. intro L. unfold count. pose proof (N.div_str_pos (w+6) 7 ltac:(lia)). lia. Qed.
  Lemma next w : 7<w -> count w=S (count (w-7)).
  Proof.
    intro L. unfold count. replace (w+6) with (w-7+6+1*7) by lia.
    rewrite N.div_add by lia. lia.
  Qed.
  Lemma short w : 0<w<=7 -> count w=1%nat.
  Proof.
    intro L. unfold count. replace ((w+6)/7) with 1 by (apply N.div_unique with (w-1);lia).
    reflexivity.
  Qed.

  Lemma pair signed w a z c :
    leb signed w a=Some (z,c) <->
      groups signed (count w) a=Some (z,c) /\ bounded signed w z=true.
  Proof.
    unfold leb,bind,count,check. destruct (groups _ _ _) as [[v t]|];[|split;[discriminate|intros [H _];discriminate]].
    split.
    - destruct (bounded signed w v) eqn:X;[|discriminate]. intro H. inversion H;subst. now split.
    - intros [H E]. inversion H;subst. now rewrite E.
  Qed.
  Theorem sound signed w a z c :
    0<w -> leb signed w a=Some (z,c) -> integer signed w a z c.
  Proof.
    revert w a z c. assert (D:forall n w a z c,0<w -> count w=n ->
      groups signed n a=Some (z,c) -> bounded signed w z=true -> integer signed w a z c).
    { induction n as [|n IH];intros w a z c L U K H;[discriminate|].
      apply then_read in K as [b [t [E F]]]. destruct (N.ltb_spec b 128).
      - inversion F;subst. apply last;[exact E|now apply terminal].
      - apply then_read in F as [v [r [J M]]]. inversion M;subst z c.
        assert (W:7<w).
        { destruct (N.lt_ge_cases 7 w);[assumption|]. rewrite short in U by lia.
          injection U as <-. discriminate. }
        pose proof (proj2 (proj2 (octet _ _ _ E))) as B0.
        eapply more;[exact W|exact E|lia|].
        refine (IH (w-7) t v r ltac:(lia) _ J _).
        rewrite next in U by lia. congruence. now apply (peel signed w b v W ltac:(lia)). }
    intros w a z c L E. apply pair in E. exact (D _ _ _ _ _ L eq_refl (proj1 E) (proj2 E)).
  Qed.
  Theorem complete signed w a z c :
    0<w -> integer signed w a z c -> leb signed w a=Some (z,c).
  Proof.
    intros L G. induction G.
    - apply pair. split.
      + destruct (count w) eqn:V;[pose proof (room w L);lia|]. apply then_read.
        exists b,c. split;[exact H|]. rewrite (proj2 (N.ltb_lt _ _) (proj1 H0)). reflexivity.
      + now apply terminal;[apply H0|].
    - specialize (IHG ltac:(lia)). apply pair in IHG as [R E].
      apply pair. split.
      + rewrite next by lia. apply then_read. exists b,c. split;[exact H0|].
        rewrite (proj2 (N.ltb_ge _ _) H1). apply then_read. exists z,t. now split.
      + pose proof (proj2 (proj2 (octet _ _ _ H0))). now apply peel;[|lia|].
  Qed.

  Corollary index32 a n b :
    u32 a=Some (n,b) <-> integer false 32 a (Z.of_N n) b.
  Proof.
    split.
    - intro E. apply sound;[lia|exact (proj1 (Prefix.u32 _ _ _ E))].
    - intro G. apply then_read. exists (Z.of_N n),b. split;[now apply complete|].
      unfold ret. now rewrite N2Z.id.
  Qed.
  Corollary unique s w a z b z' b' :
    0<w -> integer s w a z b -> integer s w a z' b' -> z=z' /\ b=b'.
  Proof.
    intros W A B. apply complete in A,B;[split;congruence|lia|lia].
  Qed.
  Example padded : integer true 32 (at_byte 0 [255;255;255;255;127]) (-1) (at_byte 5 []).
  Proof. apply sound;[lia|reflexivity]. Qed.
  Example malformed : forall z t,~integer true 32 (at_byte 0 [128;128;128;128;8]) z t.
  Proof. intros z t H. apply complete in H;[discriminate|lia]. Qed.
End LebGrammar.
