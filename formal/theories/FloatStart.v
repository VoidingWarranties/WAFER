(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export FloatIssue.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue.
Module FloatStart.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition route op :=
    if to_int op then ToInt else if from_int op then IntegerMag else
    if resize op then Normal else if test op (Logic.le F.fn 5) then Integral else
    if test op (Logic.among F.fn [7;8]) then Order else Unpack.
  Definition invalid s := to_int (s Op) && truth (compute (F.special F.ex) s pins).
  Lemma invalid_bit s :
    backed s -> truth (compute F.invalid s pins)=invalid s.
  Proof.
    intro O. change (truth (N.land (compute F.to_integer s pins)
      (compute (F.special F.ex) s pins))=invalid s).
    rewrite (bool_signal _ _ O),(bool_signal (F.special F.ex) _ O),Addresses.and_flag,truth_flag.
    reflexivity.
  Qed.
  Lemma mode s r d :
    backed s ->
    Mirror.run route_patch s pins r d=
      if invalid s then Mirror.run (Logic.putn Fault 3) s pins r d else
      if truth (compute F.fast s pins) then d else
      Mirror.run (Logic.ngoto (route (s Op))) s pins r d.
  Proof.
    intro O. unfold route_patch,Logic.when_,route. rewrite !Cycle.if_run,(invalid_bit _ O).
    change (compute (inv F.fast) s pins) with (1-compute F.fast s pins).
    rewrite (bool_signal F.fast _ O). rewrite truth_flag.
    change (truth (compute F.to_integer s pins)) with (to_int (s Op)).
    change (truth (compute F.from_integer s pins)) with (from_int (s Op)).
    change (truth (compute F.resize s pins)) with (resize (s Op)).
    change (truth (compute (Logic.le F.fn 5) s pins)) with (test (s Op) (Logic.le F.fn 5)).
    change (truth (compute (Logic.among F.fn [7;8]) s pins)) with (test (s Op) (Logic.among F.fn [7;8])).
    destruct (invalid s);[reflexivity|]. destruct (truth (compute F.fast s pins));[reflexivity|].
    destruct (to_int (s Op)),(from_int (s Op)),(resize (s Op)),(test (s Op) (Logic.le F.fn 5)),
      (test (s Op) (Logic.among F.fn [7;8]));reflexivity.
  Qed.
  Lemma clock s r c fast v :
    starting s -> choice (s Op)=c -> value s c=(fast,v) ->
    observation r=false -> r<>State -> r<>Done ->
    step s r=if invalid s then Mirror.run (Logic.putn Fault 3) s pins r (seed s r)
      else if fast then seed s r else Mirror.run (Logic.ngoto (route (s Op))) s pins r (seed s r).
  Proof.
    intros A0 G V R S D. pose proof (decision s) as T. rewrite G,V in T.
    pose proof (f_equal fst T) as L. change (truth (compute F.fast s pins)=fast) in L. rewrite (setup _ _ A0 R S D),mode by exact (proj1 (proj1 (proj1 A0))).
    now rewrite L.
  Qed.

  Lemma bypass s op c v :
    issue s -> s Op=op -> floating op=true -> to_int op=false ->
    choice op=c -> value s c=(true,v) -> calculated s 2 v 0.
  Proof.
    intros A0 <- F0 T G V.
    pose proof (decision s) as Y0. rewrite G,V in Y0.
    pose proof (f_equal snd Y0) as D. change (compute F.direct s pins=v) in D.
    assert (J:forall r,observation r=false -> r<>State -> r<>Done -> step s r=seed s r).
    { intros r O S H. rewrite (clock _ _ _ _ _ (conj A0 F0) G V O S H).
      unfold invalid. now rewrite T. }
    assert (K:clocked s) by (left;exact A0).
    refine (NumericPath.extend _ 1 _ 1 _ _ (tick K) _).
    apply NumWords.finish.
    - apply arriving;[exact A0|]. rewrite J by (try discriminate;reflexivity). reflexivity.
    - unfold NumWords.result. rewrite (J C) by (try discriminate;reflexivity).
      rewrite (frozen _ Op K eq_refl),F0. exact D.
    - rewrite J by (try discriminate;reflexivity). reflexivity.
  Qed.
  Lemma direct op a x c :
    floating op=true -> to_int op=false -> choice op=F.fast_value c ->
    (forall s:file, s Op=op -> s Data=NumericInstruction.left a -> s Y=NumericInstruction.right a ->
      compute c s pins=Linear.raw x) ->
    NumericInstruction.verifies op a 2 (NumericInstruction.ok x).
  Proof.
    intros G T V H s A0 P0 D Y0.
    apply (bypass _ _ _ _ A0 P0 G T V). unfold value,F.fast_value. cbn [fst snd].
    rewrite (H _ P0 D Y0). reflexivity.
  Qed.
  Lemma slow s c v :
    starting s -> choice (s Op)=c -> value s c=(false,v) -> invalid s=false ->
    running (step s) (route (s Op)) /\
    (forall r,observation r=false -> r<>State -> r<>Done -> r<>NState -> step s r=seed s r).
  Proof.
    intros A0 G V Q. split.
    - apply arriving;[exact (proj1 A0)|]. rewrite (clock s NState c false v A0 G V eq_refl
      ltac:(discriminate) ltac:(discriminate)),Q. destruct (route (s Op));reflexivity.
    - intros r O S D R. rewrite (clock _ _ _ _ _ A0 G V O S D),Q.
      destruct r;try contradiction;reflexivity.
  Qed.
  Lemma rejected s :
    starting s -> invalid s=true -> calculated s 2 (compute F.direct s pins) 3.
  Proof.
    intros A0 V. assert (J:forall r,observation r=false -> r<>State -> r<>Done ->
      step s r=Mirror.run (Logic.putn Fault 3) s pins r (seed s r)).
    { intros r O S H. rewrite (setup _ _ A0 O S H),mode by exact (proj1 (proj1 (proj1 A0))).
      now rewrite V. }
    assert (K:clocked s) by (left;exact (proj1 A0)).
    refine (NumericPath.extend _ 1 _ 1 _ _ (tick K) _).
    apply NumWords.finish.
    - apply arriving;[exact (proj1 A0)|]. rewrite J by (try discriminate;reflexivity). reflexivity.
    - unfold NumWords.result. rewrite (J C) by (try discriminate;reflexivity).
      rewrite (frozen _ Op K eq_refl),(proj2 A0). reflexivity.
    - rewrite J by (try discriminate;reflexivity). reflexivity.
  Qed.
End FloatStart.
