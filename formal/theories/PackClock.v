(* SPDX-License-Identifier: Apache-2.0 *)
(* The last three clocks of floating-point arithmetic, including the
   carry into the exponent, subnormal transition and saturation. *)
From WAFER Require Export RoundBits.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue.
Module PackClock.
  Module R:=RoundBits.
  Module E:=Exponent.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition minimum w:=(1-W.bias w)%Z.
  Definition digits w k q:=((k-minimum w)*W.unit w+Z.of_N q)%Z.
  Definition encode w b k q:=W.encode w b (Z.to_N (Z.min (W.inf w) (digits w k q))).
  Lemma unit w : Z.of_N (R.unit w)=W.unit w.
  Proof. destruct w;reflexivity. Qed.
  Lemma size w : W.inf w=((W.bias w-minimum w+2)*W.unit w)%Z /\
    (-1022<=minimum w<0)%Z /\ (0<W.bias w<=1023)%Z /\ (0<W.unit w)%Z.
  Proof. destruct w;repeat split;compute;try reflexivity;discriminate. Qed.
  Lemma fits w k q : (minimum w<=k<=W.bias w)%Z -> q<2*R.unit w ->
    Z.min (W.inf w) (digits w k q)=digits w k q.
  Proof.
    intros B0 Q0. destruct (size w) as [M [_ [_ P]]].
    pose proof (unit w). apply Z.min_r. unfold digits. rewrite M. nia.
  Qed.
  Lemma large w b k q : (W.bias w<k)%Z -> R.unit w<=q ->
    W.raw w (W.infinity w b)=encode w b k q.
  Proof.
    intros K Q0. destruct (size w) as [M [_ [_ P]]].
    pose proof (unit w). rewrite W.word. unfold encode.
    rewrite Z.min_l by (unfold digits;rewrite M;nia). reflexivity.
  Qed.
  Lemma maximum s w : dst (s Op)=w -> compute U.max_exp s pins=E.enc (W.bias w).
  Proof.
    intro P. unfold U.max_exp. rewrite Addresses.mux_run.
    change (truth (compute F.dst64 s pins)) with (dst (s Op)). rewrite P. destruct w;reflexivity.
  Qed.
  Lemma floor s w : dst (s Op)=w -> compute U.min_exp s pins=E.enc (minimum w).
  Proof.
    intro P. unfold U.min_exp. rewrite Addresses.mux_run.
    change (truth (compute F.dst64 s pins)) with (dst (s Op)). rewrite P. destruct w;reflexivity.
  Qed.
  Lemma compare s w k : dst (s Op)=w -> s EA=E.enc k -> E.valid k ->
    truth (compute (Mirror.cmp true cGt U.ea U.max_exp) s pins)=(W.bias w <? k)%Z.
  Proof.
    intros P H D. change (truth (flag (Words.signed 13 (compute U.max_exp s pins)
                                      <? Words.signed 13 (s EA))%Z)=(W.bias w <? k)%Z).
    rewrite truth_flag,(maximum _ _ P),H,!E.signed;try reflexivity;
    unfold E.valid in *;pose proof (size w);lia.
  Qed.

  Definition field_exp w k:=(E.enc (k+W.bias w) mod (2^Z.to_N (W.ew w))).
  Definition normal w b a k:=W.encode w b
    ((if 2^62 <=? a then field_exp w k else 0)*R.unit w + a/R.gain w mod R.unit w).
  Lemma bits s w k b :
    dst (s Op)=w -> s EA=E.enc k -> s Sign=flag b -> E.valid k -> s A<2^63 ->
    compute U.packed s pins=
      if (W.bias w <? k)%Z then W.raw w (W.infinity w b) else normal w b (s A) k.
  Proof.
    intros P H D V L. unfold U.packed. rewrite Addresses.mux_run,(compare _ _ _ P H V).
    rewrite (FloatSpecial.infinity s w U.sign b P D).
    destruct (W.bias w <? k)%Z;[reflexivity|]. rewrite Addresses.mux_run.
    change (truth (compute F.dst64 s pins)) with (dst (s Op)). rewrite P.
    assert (M:compute U.biased s pins=E.enc (k+W.bias w)).
    { change (clip 13 (s EA+compute U.max_exp s pins)=E.enc (k+W.bias w)).
      rewrite H,(maximum _ _ P). apply E.add. }
    assert (Q:truth (field 62 1 (s A))=(2^62 <=? s A)) by (now rewrite R.leading,truth_flag).
    unfold normal,field_exp,W.encode. rewrite <-M,<-D,<-Q.
    replace (compute U.biased s pins mod 2^Z.to_N (W.ew w)) with
      (field 0 (Z.to_nat (W.ew w)) (compute U.biased s pins)) by (rewrite NumWords.low;destruct w;reflexivity).
    destruct w;reflexivity.
  Qed.

  Lemma exp_ok w k : (minimum w<=k<=W.bias w)%Z ->
    Z.of_N (field_exp w k)=(k+W.bias w)%Z.
  Proof.
    intro H. pose proof (size w). unfold minimum in *.
    unfold field_exp. rewrite E.nonnegative by lia.
    rewrite N.mod_small;[now rewrite Z2N.id by lia|]. (destruct w;[change (Z.to_N (k+1023)<2048);change (1-1023<=k<=1023)%Z in H|change (Z.to_N (k+127)<256);change (1-127<=k<=127)%Z in H];lia).
  Qed.
  Definition ready w a k := (minimum w<=k<3900)%Z /\ a<2^63 /\
    (2^62<=a \/ k=minimum w).
  Lemma word w a k b : ready w a k ->
    (if (W.bias w <? k)%Z then W.raw w (W.infinity w b) else normal w b a k)=
    encode w b k (a/R.gain w).
  Proof.
    intros [K [L J]]. pose proof (R.sizes w) as [_ [_ [_ [X [Y0 _]]]]].
    pose proof (R.positive w). pose proof (unit w).
    assert (B0:a/R.gain w<2*R.unit w) by (apply N.Div0.div_lt_upper_bound;nia).
    destruct (Z.ltb_spec (W.bias w) k).
    - apply large;[assumption|]. pose proof (size w). apply N.div_le_lower_bound;destruct J;nia.
    - unfold normal,encode. rewrite fits by lia. f_equal.
      apply N2Z.inj. unfold digits. pose proof (size w). rewrite Z2N.id;[|apply Z.add_nonneg_nonneg;[apply Z.mul_nonneg_nonneg|apply N2Z.is_nonneg];lia].
      destruct (N.leb_spec (2^62) a).
      + assert (M:R.unit w<=a/R.gain w) by (apply N.div_le_lower_bound;nia).
        replace (a/R.gain w mod R.unit w) with (a/R.gain w-R.unit w)
          by (apply N.mod_unique with 1;lia).
        rewrite N2Z.inj_add,N2Z.inj_mul,N2Z.inj_sub,exp_ok by lia.
        unfold minimum. rewrite unit. ring.
      + assert (M:a/R.gain w<R.unit w) by (apply N.Div0.div_lt_upper_bound;nia).
        rewrite N.mod_small by exact M. rewrite N.mul_0_l,N.add_0_l. replace k with (minimum w) by lia. ring.
  Qed.
  Record active s p w b a k : Prop := {
    live : running s p;
    fp : floating (s Op)=true;
    dest : dst (s Op)=w;
    sign : s Sign=flag b;
    fault : s Fault=0;
    mant : s A=a;
    exp : s EA=E.enc k
  }.
  Lemma pack s w b a k :
    active s Pack w b a k -> ready w a k ->
    calculated s 2 (encode w b k (a/R.gain w)) 0.
  Proof.
    intros [G X P H D M0 K] J. pose proof (fire _ _ G) as Z0.
    apply (NumericPath.extend _ 1 _ 1 _ _ (tick Z0)).
    apply NumWords.finish.
    - apply (proceed _ _ _ G ltac:(discriminate)).
      rewrite (Stages.once _ _ NState G eq_refl ltac:(discriminate) ltac:(discriminate)). reflexivity.
    - unfold result. rewrite (frozen _ Op Z0 eq_refl),X.
      rewrite (Stages.once _ _ C G eq_refl ltac:(discriminate) ltac:(discriminate)).
      change (compute U.packed s pins=encode w b k (a/R.gain w)).
      rewrite (bits s w k b P K H),M0;[apply word;assumption|unfold E.valid;pose proof (size w);unfold ready in J;lia|unfold ready in J;lia].
    - rewrite (Stages.once _ _ Fault G eq_refl ltac:(discriminate) ltac:(discriminate)). exact D.
  Qed.

  Lemma total s w : running s Round -> dst (s Op)=w -> s A<2^63 ->
    compute U.sum s pins=R.sum w (s A).
  Proof.
    intros G P L. rewrite Carry.sum,(Carry.total _ (proj1 G)).
    assert (E0:Carry.wide (compute U.partial s pins) (compute U.term s pins)
      (truth (compute U.do_sub s pins))=s A+compute U.increment s pins).
    { rewrite (Carry.at_mode _ _ G). reflexivity. }
    rewrite E0. unfold U.increment. rewrite Addresses.mux_run.
    assert (D:truth (compute (Logic.doing Integral) s pins)=false).
    { rewrite (Carry.at_mode _ _ G). reflexivity. }
    rewrite D,Addresses.mux_run.
    change (truth (compute F.dst64 s pins)) with (dst (s Op)). rewrite P.
    assert (L0: (if w then compute (Logic.pad 53 (Logic.zeros 10 U.inc_round)) s pins
             else compute (Logic.pad 24 (Logic.zeros 39 U.inc_round)) s pins)
      =R.up w (s A)*R.gain w)
      by (rewrite <-(R.inc_round _ _ P),<-(N.add_0_r (compute U.inc_round s pins*R.gain w));
          destruct w;reflexivity).
    transitivity (R.sum w (s A) mod 2^64);[unfold R.sum;rewrite <-L0;reflexivity|]. apply N.mod_small. exact (proj1 (R.total w _ L)).
  Qed.

  Definition row (s:file) p := forall r,observation r=false -> r<>State -> r<>Done ->
      step s r=execute p s pins r.
  Ltac field_clock J := rewrite J by (try discriminate;reflexivity);try reflexivity.
  Lemma advance s p w b a k q a' k' :
    active s p w b a k -> p<>Finish ->
    step s NState=number q -> step s Sign=flag b -> step s Fault=0 ->
    step s A=a' -> step s EA=E.enc k' ->
    active (step s) q w b a' k'.
  Proof.
    intros [G X P H D M0 K] N0 L U0 T I0 H0.
    constructor;try assumption;[exact (proceed _ _ _ G N0 L)| |];
      rewrite (frozen _ Op (fire _ _ G) eq_refl);assumption.
  Qed.
  Lemma clock s w a :
    running s Round -> dst (s Op)=w -> s A=a -> a<2^63 ->
    row s (both
      (if 2^63 <=? R.sum w a then both (put A (U.shr U.sum)) (put EA (Logic.inc U.ea))
       else put A U.sum) (Logic.ngoto Pack)).
  Proof.
    intros G P <- L r O X D. rewrite (Stages.once _ _ r G O X D).
    change (Cycle.operation (number Round)) with U.round.
    unfold U.round,execute. rewrite !Cycle.both_run,Cycle.if_run.
    change (compute (Logic.atbit 63 U.sum) s pins) with (Words.field 63 1 (compute U.sum s pins)).
    rewrite (total s w G P L).
    assert (Y0:Words.field 63 1 (R.sum w (s A))=flag (2^63<=?R.sum w (s A))).
    { change (R.sum w (s A)/2^63 mod 2=flag (2^63<=?R.sum w (s A))).
      rewrite R.high by lia. rewrite N.mod_small by exact (proj1 (R.total w _ L)). reflexivity. }
    rewrite Y0,truth_flag. destruct (2^63 <=? R.sum w (s A));reflexivity.
  Qed.
  Theorem round s w b a k :
    active s Round w b a k -> ready w a k -> (k<=3800)%Z ->
    calculated s 3 (encode w b k (R.rounded w a)) 0.
  Proof.
    intros T J Z0. destruct T as [G X P H D M0 K] eqn:T0.
    destruct J as [V [L Q]]. pose proof (clock _ _ _ G P M0 L) as J.
    destruct (R.total w _ L) as [U0 [Y0 [Z1 Z2]]].
    assert (S0:compute U.sum s pins=R.sum w a) by (rewrite (total s w G P) by lia;now rewrite M0).
    apply (NumericPath.extend _ 1 _ 2 _ _ (tick (fire _ _ G))).
    destruct (N.leb_spec (2^63) (R.sum w a)) as [A0|A0].
    - rewrite (R.over _ _ L) in A0. destruct (R.top w a L A0) as [L0 V0].
      replace (encode w b k (R.rounded w a)) with (encode w b (k+1) (R.sum w a/2/R.gain w)).
      + apply pack;[eapply advance;[exact T|discriminate| | | | |]|unfold ready;lia];
          field_clock J;try assumption.
        * change (compute (U.shr U.sum) s pins=R.sum w a/2).
          now rewrite Stages.shr,S0 by exact (proj1 G).
        * change (clip 13 (s EA+1)=E.enc (k+1)). now rewrite K,E.inc.
      + unfold encode,digits. rewrite V0,A0,N2Z.inj_mul,unit.
        replace (Z.of_N 2) with 2%Z by reflexivity. f_equal. f_equal. f_equal. ring.
    - rewrite <-Y0. apply pack.
      + eapply advance;[exact T|discriminate| | | | |];field_clock J;assumption.
      + unfold ready. unfold R.sum in *. lia.
  Qed.
End PackClock.
