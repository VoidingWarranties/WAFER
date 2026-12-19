(* SPDX-License-Identifier: Apache-2.0 *)
(* This is the complete predicate table computed from a subtraction,
   including the disturbed signed order at the sign-bit boundary. *)
From Sable Require Export IntegerAdd.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath WasmWord.
Module Predicate.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module I:=Logic.IntUnit.
  Definition test n (e s u:bool) :=
    if n=?1 then e else if n=?2 then negb e else if n=?3 then s else
    if n=?4 then u else if n=?5 then negb e && negb s else
    if n=?6 then negb e && negb u else if n=?7 then e || s else
    if n=?8 then e || u else if n=?9 then negb s else negb u.
  Definition gates (n:signal 5) (e s u:signal 1) :=
    Logic.cases n [(1,e);(2,inv e);(3,s);(4,u);
      (5,band (inv e) (inv s));(6,band (inv e) (inv u));
      (7,bor e s);(8,bor e u);(9,inv s)] (inv u).
  Lemma not_flag b : 1-flag b=flag (negb b).
  Proof. now destruct b. Qed.
  Lemma table s n e a b i x y z :
    compute n s pins=i -> compute e s pins=flag x ->
    compute a s pins=flag y -> compute b s pins=flag z ->
    compute (gates n e a b) s pins=flag (test i x y z).
  Proof.
    intros <- E A B0. unfold gates. rewrite Dispatch.cases. unfold test.
    cbn [Dispatch.pick fold_right fst snd].
    repeat match goal with
    | |- context [compute (if compute n s pins =? clip 5 ?v then _ else _) s pins] =>
        change (clip 5 v) with v;destruct (compute n s pins =? v)
    end;try assumption.
    all: cbn [inv band bor unary binary compute];change (white 1) with 1;
      rewrite ?E,?A,?B0,?not_flag,?Addresses.or_flag,?Addresses.and_flag;reflexivity.
  Qed.

  Lemma zero a b : a<2^64 -> b<2^64 ->
    (Carry.word a b true =? 0)=(a =? b).
  Proof.
    intros X Y0. unfold Carry.word,Carry.wide. apply Bool.eq_true_iff_eq.
    rewrite !N.eqb_eq. destruct (N.le_gt_cases b a).
    - replace (2^64+a - b) with (a - b+1*2^64) by lia.
      rewrite N.Div0.mod_add,N.mod_small by lia. lia.
    - rewrite N.mod_small by lia. lia.
  Qed.
  Lemma signed_order w a b : a<modulus w -> b<modulus w ->
    (if negb (Bool.eqb (negative w a) (negative w b)) then negative w a else a <? b)=
    (signed w a <? signed w b)%Z.
  Proof.
    intros X Y0. unfold signed,negative. destruct (N.leb_spec (half w) a),
      (N.leb_spec (half w) b),(N.ltb_spec a (half w)),(N.ltb_spec b (half w));
      try lia;cbn [Bool.eqb negb];apply Bool.eq_true_iff_eq;rewrite Z.ltb_lt;
      destruct (N.ltb_spec a b);split;try discriminate;try reflexivity;lia.
  Qed.
  Definition equal := Logic.is U.sum 0.
  Definition unsigned := inv U.carry.
  Definition less := mux (nes I.sx I.sy) I.sx unsigned.
  Lemma unsigned_ok s a b :
    backed s -> compute U.total s pins=Carry.wide a b true -> b<2^64 ->
    compute unsigned s pins=flag (a <? b).
  Proof.
    intros O T L. change (1-compute U.carry s pins=flag (a <? b)).
    rewrite (Carry.bit _ O),T. fold (Carry.carry a b true).
    now rewrite (Carry.borrow _ _ L),not_flag,N.ltb_antisym.
  Qed.
  Lemma signed_ok s a b w :
    compute unsigned s pins=flag (a <? b) ->
    s Data=a -> s Y=b -> NumWords.wide (s Op)=w ->
    a<modulus w -> b<modulus w ->
    compute less s pins=flag (signed w a <? signed w b)%Z.
  Proof.
    intros U0 X Y0 W L M.
    assert (A:compute I.sx s pins=flag (negative w a)).
    { unfold I.sx. rewrite NumWords.signbit.
      change (truth (compute I.wide s pins)) with (NumWords.wide (s Op)).
      change (compute Logic.x s pins) with (s Data). rewrite W,X. now apply sign. }
    assert (B0:compute I.sy s pins=flag (negative w b)).
    { unfold I.sy. rewrite NumWords.signbit.
      change (truth (compute I.wide s pins)) with (NumWords.wide (s Op)).
      change (compute Logic.y s pins) with (s Y). rewrite W,Y0. now apply sign. }
    unfold less. rewrite Addresses.mux_run.
    change (truth (compute (nes I.sx I.sy) s pins))
      with (truth (flag (negb (compute I.sx s pins =? compute I.sy s pins)))).
    rewrite A,B0,U0,truth_flag,<-(signed_order _ _ _ L M).
    now destruct (negative w a),(negative w b).
  Qed.

  Lemma concrete : I.predicate U.total=gates I.fn equal less unsigned.
  Proof. unfold I.predicate,gates,less,unsigned,equal,U.sum,U.carry. reflexivity. Qed.
  Definition answer w n a b :=
    test n (a =? b) (signed w a <? signed w b)%Z (a <? b).
  Lemma predicate s w a b :
    backed s -> s Data=a -> s Y=b -> NumWords.wide (s Op)=w ->
    a<modulus w -> b<modulus w ->
    compute U.total s pins=Carry.wide a b true ->
    compute (I.predicate U.total) s pins=flag (answer w (NumWords.fn (s Op)) a b).
  Proof.
    intros O X Y0 W L M T.
    rewrite concrete. unfold answer.
    pose proof (capped w) as K.
    pose proof (unsigned_ok _ _ _ O T ltac:(lia)) as R.
    apply (table s I.fn equal less unsigned (NumWords.fn (s Op)) (a =? b) (signed w a <? signed w b)%Z (a <? b));[reflexivity| |exact (signed_ok _ _ _ _ R X Y0 W L M)|exact R].
    change (flag (compute U.sum s pins =? 0)=flag (a =? b)).
    rewrite Carry.sum,T. f_equal. exact (zero a b ltac:(lia) ltac:(lia)).
  Qed.

  Theorem compare op w a b :
    NumWords.floating op=false -> IntegerIssue.decode op=IntegerIssue.Sum ->
    NumWords.comparing op=true -> NumWords.wide op=w ->
    a<modulus w -> b<modulus w ->
    contract op a b 3 (flag (answer w (NumWords.fn op) a b)) 0.
  Proof.
    intros F K M W L R s O E X Y0.
    assert (S:IntegerIssue.starting s) by (split;[exact O|now rewrite E]).
    rewrite <-E in K. apply AddClock.calculates;[exact S|exact K|].
    intro H. destruct (IntegerIssue.sum _ S K) as [_ [_ [A1 [B1 N]]]].
    assert (G:clocked s) by now left.
    assert (T:compute U.total (step s) pins=Carry.wide a b true).
    { rewrite (Carry.add _ H),A1,B1,N,truth_flag,E,X,Y0,M,W,(select _ _ L),(select _ _ R).
      reflexivity. }
    pose proof (frozen s Op G eq_refl) as P.
    assert (Z:NumWords.wide (step s Op)=w) by now rewrite P,E.
    pose proof (predicate (step s) w a b (proj1 H)
      ltac:(now rewrite (frozen _ Data G eq_refl)) ltac:(now rewrite (frozen _ Y G eq_refl))
      Z L R T) as V.
    unfold AddClock.value,NumWords.result. rewrite P,E,M,V,P,E,F,W. cbn [orb].
    apply select. pose proof (flag_bound (answer w (NumWords.fn op) a b)).
    destruct w;unfold modulus,WasmWord.width;lia.
  Qed.
End Predicate.
