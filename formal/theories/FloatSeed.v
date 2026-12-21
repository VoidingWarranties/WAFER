(* SPDX-License-Identifier: Apache-2.0 *)
(* Fixed point on entry to the arithmetic unit. The unbiased exponent
   refers to bit 62 and the smaller subnormals have no implicit bit. *)
From WAFER Require Export Exponent.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue.
Module FloatSeed.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module B:=FloatFields.
  Module E:=Exponent.
  Module S:=FloatSpecial.
  Definition gain (w:bool):=if w then 2^10 else 2^39.
  Definition mant w a :=
    (if Z.to_N (B.exp w a) =? 0 then 0 else 2^62)+Z.to_N (B.frac w a)*gain w.
  Definition power w a:=(Z.max 1 (B.exp w a)-W.bias w)%Z.
  Lemma zero w s :
    mant w (W.zero w s)=0 /\ power w (W.zero w s)=(1-W.bias w)%Z.
  Proof. destruct w;split;reflexivity. Qed.
  Lemma finite w s m e prf :
    let a:=W.finite w s m e prf in
    mant w a=N.pos m*gain w /\ power w a=(e+W.mw w)%Z.
  Proof.
    intro a. destruct (W.bounded _ _ _ prf) as [L [K D]].
    unfold mant,power,a. cbn [W.finite B.exp B.frac]. unfold B.tiny.
    destruct (Z.ltb_spec (Z.pos m) (W.unit w)).
    - assert (e=W.emin w) by lia. subst e. split;[reflexivity|destruct w;reflexivity].
    - rewrite (proj2 (N.eqb_neq (Z.to_N (e-W.emin w+1)) 0) ltac:(lia)).
      destruct w;cbv [W.prec W.emax W.emin W.bias W.ew W.mw W.unit gain] in *;split;lia.
  Qed.
  Lemma bounds w a :
    mant w a<2^63 /\ (-1022<=power w a<=1024)%Z.
  Proof.
    unfold mant,power. destruct (B.range w a) as [X [H _]].
    destruct (_ =? 0);destruct w;
      cbv [W.prec W.emax W.emin W.bias W.ew W.mw W.unit W.special gain] in *;split;lia.
  Qed.
  Lemma normal w s m e prf :
    let a:=W.finite w s m e prf in
    (0<=power w a)%Z -> 2^62<=mant w a.
  Proof.
    intro a. unfold a. destruct (finite w s m e prf) as [X Y0].
    rewrite X,Y0. destruct (W.bounded _ _ _ prf) as [_ [_ H]].
    destruct w;cbv [gain W.unit W.emin W.emax W.prec W.ew W.mw] in *;lia.
  Qed.
  Lemma significand s w x a :
    B.has s w x a ->
    compute (F.mantissa (F.exponent x) (F.frac x)) s pins=mant w a.
  Proof.
    intro D.
    change (flag (negb (compute (F.exponent x) s pins =? 0))*2^62+
      (compute (F.frac x) s pins*2^10+0)=mant w a).
    rewrite (B.exponent _ _ _ _ D),(B.fraction _ _ _ _ D).
    unfold mant. destruct w;destruct (Z.to_N _ =? 0);cbv [gain B.shift flag negb];lia.
  Qed.
  Lemma unbiased s w x a :
    B.has s w x a -> compute (F.unbiased (F.exponent x)) s pins=E.enc (power w a).
  Proof.
    intro D.
    change (clip 13 (modulus 13+
      (if truth (flag (compute (F.exponent x) s pins =? 0))
       then 1 else compute (F.exponent x) s pins)-
      (if src (s Op) then 1023 else 127))=E.enc (power w a)).
    rewrite (B.exponent _ _ _ _ D),(proj1 D),truth_flag.
    unfold power. rewrite <-E.sub.
    assert (P:(0<=B.exp w a<=2047)%Z).
    { pose proof (proj1 (B.range w a)). destruct w;cbv [W.special W.ew] in *;lia. }
    rewrite E.nonnegative by lia.
    assert (K:E.enc (W.bias w)=if w then 1023 else 127) by (destruct w;reflexivity).
    rewrite K. destruct (N.eqb_spec (Z.to_N (B.exp w a)) 0);
      f_equal;f_equal;f_equal;lia.
  Qed.

  Definition mul_sign op:=test op
    (band (band (inv F.to_integer) (inv F.resize)) (Logic.among F.fn [9;10])).
  Lemma sign s :
    compute F.negative s pins=
    if from_int (s Op) then compute F.int_sign s pins else
    if mul_sign (s Op) then compute F.product_sign s pins else compute F.sx s pins.
  Proof. reflexivity. Qed.
  Lemma left s w a :
    B.has s w Logic.x a -> from_int (s Op)=false ->
    compute F.mant_x s pins=mant w a /\ compute F.exp_x s pins=E.enc (power w a).
  Proof.
    intros D A0. unfold F.mant_x,F.exp_x. rewrite !Addresses.mux_run.
    change (truth (compute F.from_integer s pins)) with (from_int (s Op)).
    rewrite A0. exact (conj (significand _ _ _ _ D) (unbiased _ _ _ _ D)).
  Qed.
  Definition seed_ok s t := forall r,observation r=false -> r<>State -> r<>Done -> r<>NState ->
     t r=FloatIssue.seed s r.
  Record operand (s:file) w a : Prop := {
     sign_bit:s Sign=flag (W.sign w a);
     input:s A=mant w a;
     exponent:s EA=E.enc (power w a);
     no_fault:s Fault=0;
     sticky:s Sticky=0
  }.
  Lemma unary s t w a :
    seed_ok s t -> B.has s w Logic.x a ->
    from_int (s Op)=false -> mul_sign (s Op)=false -> operand t w a.
  Proof.
    intros J D U0 G. destruct (left _ _ _ D U0) as [X H].
    constructor;rewrite J by (try discriminate;reflexivity);try reflexivity;
      [change (compute F.negative s pins=flag (W.sign w a))|exact X|exact H].
    rewrite sign,U0,G. exact (S.sx _ _ _ D).
  Qed.
  Lemma right s t w a :
    seed_ok s t -> B.has s w Logic.y a ->
    t B=mant w a /\ t EB=E.enc (power w a).
  Proof.
    intros J D. rewrite (J B),(J EB) by (try discriminate;reflexivity).
    exact (conj (significand _ _ _ _ D) (unbiased _ _ _ _ D)).
  Qed.
End FloatSeed.
