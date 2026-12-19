(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export DivControl.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords DivControl.
Module DivPath.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition magnitude w sg x := if neg w sg x then W.modulus w-x else x.
  Definition signed (n:bool) x := if n then (-Z.of_N x)%Z else Z.of_N x.
  Definition output w sg (r:bool) x y :=
    let a:=magnitude w sg x in
    let b:=magnitude w sg y in
    signed (out w sg r x y) (if r then a mod b else a/b).
  Lemma lower w sg x : x<W.modulus w ->
    magnitude w sg x<W.modulus w /\
    (magnitude w sg x=0 <-> x=0).
  Proof.
    intro P. unfold magnitude,neg,W.negative. pose proof (W.pos w).
    rewrite W.twice in *. destruct sg;cbn [andb];[destruct (N.leb_spec (W.half w) x)|];lia.
  Qed.
  Lemma apply_sign w (n:bool) a : a<2^64 ->
    select w (if n then Carry.word 0 a true else a)=
      W.bits w (signed n (a mod W.modulus w)).
  Proof.
    intro H. unfold signed. destruct n.
    - rewrite (IntegerAdd.sum w 0 _ _ H). unfold IntegerAdd.eval.
      apply N2Z.inj. unfold W.bits. rewrite !LebDigits.repr_spec by apply W.pos.
      rewrite N2Z.inj_mod. change ((0-Z.of_N a) mod Z.of_N (W.modulus w)=
        (0-Z.of_N a mod Z.of_N (W.modulus w)) mod Z.of_N (W.modulus w))%Z.
      now rewrite Zminus_mod_idemp_r.
    - rewrite W.natural,N.Div0.mod_mod. apply W.truncate,H.
  Qed.
  Lemma absolute w sg x : x<W.modulus w -> neg w sg x=true ->
    select w (Carry.word 0 x true)=magnitude w sg x.
  Proof.
    intros B E. unfold magnitude. rewrite E. pose proof (W.capped w).
    rewrite (IntegerAdd.sum w 0 x true ltac:(lia)). unfold IntegerAdd.eval.
    apply N2Z.inj. unfold W.bits. rewrite LebDigits.repr_spec by apply W.pos.
    rewrite N2Z.inj_sub by lia. symmetry. apply Z.mod_unique with (-1)%Z.
    - unfold neg,W.negative in E. apply andb_true_iff in E. destruct E as [_ E]. apply N.leb_le in E.
      pose proof (W.pos w). rewrite W.twice in *. lia.
    - lia.
  Qed.
  Lemma neg_a s w sg r :
    running s NegA -> valid s w sg r ->
    running (step s) (after_x (neg w sg (s Y))) /\
    step s A=Carry.word 0 (s A) true /\ step s B=s B /\
    step s Count=s Count /\ step s Sign=s Sign /\ step s Fault=s Fault.
  Proof.
    intros H V. split;[apply (proceed _ _ _ H ltac:(discriminate))|repeat split];
      rewrite (Stages.once _ _ _ H) by (try discriminate;reflexivity);try reflexivity.
    - change (execute (both (put A U.sum)
        (Mirror.either I.negate_y (Logic.ngoto NegB) (Logic.ngoto PreDiv)))
        s pins NState=number (after_x (neg w sg (s Y)))).
      unfold execute. rewrite Cycle.both_run,Cycle.if_run,
        (proj1 (proj2 (signs _ _ _ _ V))),truth_flag.
      now destruct (neg w sg (s Y)).
    all: change (Cycle.operation (number NegA)) with (both (put A U.sum)
      (Mirror.either I.negate_y (Logic.ngoto NegB) (Logic.ngoto PreDiv)));
      unfold execute;rewrite Cycle.both_run,Cycle.if_run;destruct (truth (compute I.negate_y s pins));try reflexivity.
    all: change (compute U.sum s pins=Carry.word 0 (s A) true).
    all: rewrite Carry.sum,(Carry.neg _ _ H) by auto;reflexivity.
  Qed.

  Lemma neg_b s w :
    running s NegB -> wide (s Op)=w ->
    running (step s) PreDiv /\ step s A=s A /\
    step s B=select w (Carry.word 0 (s B) true) /\
    step s Count=s Count /\ step s Sign=s Sign /\ step s Fault=s Fault.
  Proof.
    intros H <-. split;[apply (proceed _ _ _ H ltac:(discriminate))|repeat split];
      rewrite (Stages.once _ _ _ H) by (try discriminate;reflexivity);try reflexivity.
    change (compute (Logic.choose64 I.wide U.sum) s pins=
      select (wide (s Op)) (Carry.word 0 (s B) true)).
    rewrite masked,Carry.sum,(Carry.neg _ _ H) by auto. reflexivity.
  Qed.
  Lemma prepare s :
    running s PreDiv ->
    running (step s) Divide /\ step s A=0 /\ step s C=s A /\ step s B=s B /\
    step s Count=s Count /\ step s Sign=s Sign /\ step s Fault=s Fault.
  Proof.
    intros H. split;[apply (proceed _ _ _ H ltac:(discriminate))|repeat split];
      rewrite (Stages.once _ _ _ H) by (try discriminate;reflexivity);reflexivity.
  Qed.
  Lemma final s w n :
    running s ApplySign -> wide (s Op)=w -> floating (s Op)=false -> s Sign=flag n ->
    calculated s 2 (W.bits w (signed n (s A mod W.modulus w))) (s Fault).
  Proof.
    intros H E F S0. pose proof (fire _ _ H) as C0.
    refine (NumericPath.extend _ 1 _ 1 _ _ (tick C0) _).
    apply NumWords.finish.
    - apply (proceed _ _ _ H ltac:(discriminate)).
      rewrite (Stages.once _ _ _ H) by (try discriminate;reflexivity). reflexivity.
    - unfold result. rewrite (frozen _ Op C0 eq_refl),F,E.
      rewrite (Stages.once _ _ C H) by (try discriminate;reflexivity).
      change (select w (compute U.int_out s pins)=W.bits w (signed n (s A mod W.modulus w))).
      unfold U.int_out. rewrite Addresses.mux_run,Carry.sum,(Carry.neg _ _ H) by auto.
      change (compute U.sign s pins) with (s Sign). rewrite S0,truth_flag.
      exact (apply_sign w n _ (Machine.bound _ (proj1 H) A)).
    - apply (unchanged _ _ _ H);try discriminate;reflexivity.
  Qed.
  Definition cycles w := N.to_nat (W.width w).
  Lemma divide s w sg r x :
    running s PreDiv -> s Op=op w sg r ->
    s Count=W.width w -> 0 < s B -> x<W.modulus w -> s A mod W.modulus w=x ->
    calculated s (1+(cycles w+2))
      (W.bits w (signed (truth (s Sign)) (DivideClock.answer (s Op) x (s B)))) (s Fault).
  Proof.
    intros H E M D X V. pose proof (fire _ _ H) as J.
    destruct (prepare _ H) as [R [A0 [Y0 [B0 [N [S0 F]]]]]].
    pose proof (frozen _ Op J eq_refl) as K.
    assert (L:s Count=W.width w -> 0 < step s Count)
      by (intro;rewrite N,M;apply W.width_positive).
    destruct (DivideClock.loop (cycles w) _ w x R ltac:(rewrite K,E,size;reflexivity)
      X (L M) ltac:(unfold cycles;rewrite N,M,N2Nat.id;reflexivity)
      ltac:(rewrite N,M,A0,Y0,B0;exact (LongDivision.start w _ _ _ X D V)))
      as [t [P [Q [S1 [F1 T]]]]].
    assert (O0:t Op=op w sg r) by (now rewrite (carried _ _ _ P Op eq_refl),K,E).
    pose proof (final t w (truth (s Sign)) Q ltac:(rewrite O0;apply size)
      ltac:(rewrite O0;apply fp) ltac:(rewrite S1,S0;exact (BusStep.one _ (Machine.bound _ (proj1 H) Sign)))) as U0.
    rewrite F1,F,T,K,B0 in U0.
    exact (NumericPath.extend _ _ _ _ _ _ (tick J) (NumericPath.extend _ _ _ _ _ _ P U0)).
  Qed.
  Lemma weaker s m n a f : (m<=n)%nat -> calculated s m a f -> calculated s n a f.
  Proof. intros K [k [t [U0 V]]]. exists k,t. split;[lia|exact V]. Qed.
  Definition result_of w sgn o x d :=
    W.bits w (signed (truth sgn) (DivideClock.answer o x d)).
  Lemma second s w sg r x :
    running s (after_x (neg w sg (s Y))) -> valid s w sg r ->
    s Count=W.width w -> s B=s Y -> s Y<>0 ->
    x<W.modulus w -> s A mod W.modulus w=x ->
    calculated s (2+(cycles w+2))
      (result_of w (s Sign) (s Op) x (magnitude w sg (s Y))) (s Fault).
  Proof.
    intros H V M D Z X P. destruct V as [E [_ B0]].
    assert (Q:0<magnitude w sg (s Y)) by
      (pose proof (proj2 (lower w sg _ B0));lia).
    unfold after_x in H. destruct (neg w sg (s Y)) eqn:F.
    - destruct (neg_b _ w H ltac:(rewrite E;apply size)) as [R [A0 [G [N [S0 T]]]]].
      pose proof (fire _ _ H) as J. pose proof (frozen _ Op J eq_refl) as K.
      rewrite D,(absolute _ _ _ B0 F) in G.
      pose proof (divide (step s) w sg r x R ltac:(now rewrite K) ltac:(now rewrite N)
        ltac:(now rewrite G) X ltac:(now rewrite A0)) as U0.
      rewrite K,S0,T,G in U0. exact (NumericPath.extend _ _ _ _ _ _ (tick J) U0).
    - unfold magnitude in *. rewrite F in Q |- *. rewrite <-D in Q |- *.
      exact (weaker _ _ _ _ _ (Nat.le_succ_diag_r _) (divide s w sg r x H E M Q X P)).
  Qed.

  Lemma first s w sg r :
    running s (if neg w sg (s Data) then NegA else after_x (neg w sg (s Y))) ->
    valid s w sg r -> s Count=W.width w -> s A=s Data -> s B=s Y -> s Y<>0 ->
    calculated s (3+(cycles w+2))
      (result_of w (s Sign) (s Op) (magnitude w sg (s Data)) (magnitude w sg (s Y))) (s Fault).
  Proof.
    intros H V M A0 B0 Z. pose proof (proj1 (proj2 V)) as X.
    pose proof (proj1 (lower w sg _ X)) as T.
    destruct (neg w sg (s Data)) eqn:F.
    - destruct (neg_a _ _ _ _ H V) as [R [G [B1 [N [S0 Q]]]]].
      pose proof (fire _ _ H) as J. pose proof (frozen _ Op J eq_refl) as K.
      pose proof (frozen _ Y J eq_refl) as Y0.
      assert (L:step s A mod W.modulus w=magnitude w sg (s Data)).
      { rewrite <-W.truncate by exact (Machine.bound _ (proj1 R) A).
        now rewrite G,A0,(absolute _ _ _ X F). }
      rewrite <-Y0 in R.
      pose proof (second _ w sg r _ R (preserve _ _ _ _ J V) ltac:(now rewrite N)
        ltac:(now rewrite B1,B0,Y0) ltac:(now rewrite Y0) T L) as U0.
      rewrite K,S0,Y0,Q in U0. exact (NumericPath.extend _ _ _ _ _ _ (tick J) U0).
    - apply (weaker _ _ _ _ _ (Nat.le_succ_diag_r _)).
      apply (second _ _ _ _ _ H V M B0 Z T). rewrite A0,(N.mod_small _ _ X).
      unfold magnitude. now rewrite F.
  Qed.
  Definition budget w := (4+(cycles w+2))%nat.
  Theorem evaluated s w sg r :
    issue s -> valid s w sg r ->
    fault w sg r (s Data) (s Y)=0 ->
    calculated s (budget w) (W.bits w (output w sg r (s Data) (s Y))) 0.
  Proof.
    intros I V E. destruct (issued _ _ _ _ I V) as [R [A0 [B0 [M [S0 F]]]]].
    rewrite E in R,F. assert (J:clocked s) by now left.
    pose proof (frozen _ Data J eq_refl) as X. pose proof (frozen _ Y J eq_refl) as Y0.
    rewrite <-X,<-Y0 in R.
    assert (Z:s Y<>0).
    { unfold fault in E. destruct (s Y =? 0) eqn:N;[discriminate|now apply N.eqb_neq]. }
    pose proof (first (step s) w sg r R (preserve _ _ _ _ J V) M ltac:(now rewrite X)
      ltac:(now rewrite Y0) ltac:(now rewrite Y0)) as P.
    unfold result_of,DivideClock.answer in P.
    rewrite S0,truth_flag,(frozen _ Op J eq_refl),(proj1 V),is_rem,X,Y0,F in P.
    exact (NumericPath.extend _ _ _ _ _ _ (tick J) P).
  Qed.
  Theorem trapped s w sg r :
    issue s -> valid s w sg r ->
    fault w sg r (s Data) (s Y)<>0 ->
    exists v,calculated s (budget w) v (fault w sg r (s Data) (s Y)).
  Proof.
    intros I V E. destruct (issued _ _ _ _ I V) as [R [_ [_ [_ [_ F]]]]].
    unfold next in R. unfold truth in R. apply N.eqb_neq in E. rewrite E in R.
    eexists. refine (weaker _ 2 (budget w) _ _ ltac:(unfold budget;lia) _).
    exact (NumericPath.extend _ _ _ _ _ _ (tick (or_introl I)) (NumWords.finish _ _ _ R eq_refl F)).
  Qed.
End DivPath.
