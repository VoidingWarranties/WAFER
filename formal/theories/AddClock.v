(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export Carry IntegerIssue.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords.
Module AddClock.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition value s :=
    if comparing (s Op) then compute (I.predicate U.total) s pins
    else compute U.sum s pins.
  Lemma finish s :
    running s States.Add -> floating (s Op)=false ->
    running (step s) Finish /\ step s Fault=s Fault /\ step s C=value s.
  Proof.
    intros R F.
    assert (E:forall r,observation r=false -> r<>State -> r<>Done ->
     step s r=Mirror.run (both (put C (mux I.comparing (Logic.pad 63 (I.predicate U.total)) U.sum))
        (Logic.ngoto Finish)) s pins r (s r)).
    { intros r A B0 D. rewrite (NumericPath.run _ _ _ R A B0). unfold Cycle.clear_done.
      destruct (reg_eq_dec Done r);[congruence|].
      change (Mirror.run (Cycle.operation (number States.Add)) s pins r (s r))
        with (Mirror.run U.add s pins r (s r)).
      unfold U.add. rewrite Cycle.if_run.
      change (truth (compute Logic.floating s pins)) with (floating (s Op)). now rewrite F. }
    split;[apply (proceed _ _ _ R ltac:(discriminate))|split];rewrite E;
      try discriminate;reflexivity.
  Qed.
  Lemma calculates s v :
    IntegerIssue.starting s -> IntegerIssue.decode (s Op)=IntegerIssue.Sum ->
    (running (step s) States.Add -> result (s Op) (value (step s))=v) ->
    calculated s 3 v 0.
  Proof.
    intros A K V. destruct (IntegerIssue.sum s A K) as [J [H Q]].
    assert (G:clocked s) by (left;exact (proj1 A)).
    pose proof (frozen s Op G eq_refl) as P.
    destruct (finish _ J ltac:(rewrite P;exact (proj2 A))) as [D [B0 C0]].
    refine (NumericPath.extend _ 1 _ 2 _ _ (tick G) _).
    refine (NumericPath.extend _ 1 _ 1 _ _ (tick (fire _ _ J)) _).
    apply NumWords.finish;[exact D| |now rewrite B0].
    now rewrite C0,(frozen _ Op (fire _ _ J) eq_refl),P;apply V.
  Qed.
  Lemma unmasked op x y :
    floating op=false -> IntegerIssue.decode op=IntegerIssue.Sum -> comparing op=false ->
    let w:=wide op in
    contract op x y 3 (result op (Carry.word (select w x) (select w y) (fn op =? 4))) 0.
  Proof.
    intros F K C0 w s O E X Y0.
    assert (S:IntegerIssue.starting s) by (split;[exact O|now rewrite E]).
    rewrite <-E in K. apply calculates;[exact S|exact K|].
    intro R. destruct (IntegerIssue.sum s S K) as [_ [_ [G [H I0]]]].
    unfold value,Carry.word,w.
    rewrite (frozen _ Op (or_introl O) eq_refl),E,C0,Carry.sum,(Carry.add _ R),
      G,H,I0,truth_flag,E,X,Y0,C0. reflexivity.
  Qed.
End AddClock.
