(* SPDX-License-Identifier: Apache-2.0 *)
(* The completion flag is asserted for exactly the writeback decision.
   Faults 1, 2 and 3 at the arithmetic unit become statuses 2, 3 and 4. *)
From WAFER Require Export NumericPath.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine NumericPath.
Module NumericExit.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module B:=Logic.Bus.
  Definition failure := B.stop (Logic.inc (Logic.pad 6 (rd Fault))).
  Definition action (s:file) :=
    if s Fault =? 0 then B.push U.result else failure.
  Lemma result s r : completed s ->
    Cycle.engine s pins r=execute (action s) s pins r.
  Proof.
    intros [_ [S [D _]]]. rewrite Cycle.engine_case,S.
    change (execute Logic.DecodeUnit.execute s pins r=execute (action s) s pins r).
    unfold execute,Logic.DecodeUnit.execute,Logic.when_,action. rewrite !Cycle.if_run.
    change (truth (compute (rd Done) s pins)) with (truth (s Done)).
    change (truth (compute (Logic.nonzero (rd Fault)) s pins))
      with (truth (flag (negb (s Fault =? 0)))).
    rewrite D,truth_flag. now destruct (s Fault =? 0).
  Qed.
  Lemma wakeup s r : completed s -> observation r=false ->
    Clock.next s pins r=Cycle.clear_done r (Cycle.engine s pins r).
  Proof.
    intros [_ [S [_ N]]] E. rewrite Cycle.split,E.
    change (truth (pins RstN)) with true.
    apply Cycle.idle;[exact N|rewrite S;discriminate].
  Qed.
  Lemma writeback s r : completed s -> observation r=false -> r<>Done ->
    Clock.next s pins r=execute (action s) s pins r.
  Proof.
    intros A E D. rewrite (wakeup _ _ A E),(result _ _ A).
    unfold Cycle.clear_done. destruct (reg_eq_dec Done r);congruence.
  Qed.
  Lemma ordinary_after s : completed s -> ordinary (step s).
  Proof.
    intro Q. split;[exact (typed _ Closed.idle (proj1 Q))|].
    unfold Cycle.normal. rewrite !read_step,!wakeup by (try exact Q;reflexivity).
    unfold pins. rewrite (scheduler _ _ (proj1 Q)).
    split;[exact (proj2 (proj2 (proj2 Q)))|reflexivity].
  Qed.
  Lemma frame s : completed s -> Retire.fixed s (StackPort.result s).
  Proof.
    intro A. apply (Retire.trans _ (step s));[|apply Retire.write].
    apply Retire.unchanged. intros r R.
    assert (E:observation r=false) by (destruct r;try discriminate;reflexivity).
    assert (D:r<>Done) by (intro X;subst;discriminate).
    rewrite (read_step _ _ E),(writeback _ _ A E D).
    apply untouched;[exact (proj1 A)|].
    unfold action. destruct (s Fault =? 0);destruct r;try discriminate;reflexivity.
  Qed.
  Lemma pushed s : completed s -> s Fault=0 -> s SP<65535 ->
    LoadWord.pushes s pins (compute U.result s pins).
  Proof.
    intros Q Z L. unfold LoadWord.pushes. repeat split;
      rewrite (writeback _ _ Q) by (try discriminate;reflexivity);
      unfold execute,action;rewrite Z,N.eqb_refl,(Addresses.push_step s _ _ _ ltac:(lia));
      try reflexivity.
    change ((s SP+1) mod 65536=s SP+1). apply N.mod_small. lia.
  Qed.

  Lemma write rom mut snap s v :
    completed s -> s Fault=0 -> s SP<65535 -> compute U.result s pins=v ->
    let t:=StackPort.result s in
    Path.moves (Snapshot.closed rom mut) snap Idle s 14 [Write (StackPort.slot (s SP)) v]
      (StackPort.added snap (s SP) v) Idle t /\
    ordinary t /\ t State=number Fetch /\ t SP=s SP+1.
  Proof.
    intros O Z L V t. pose proof (pushed _ O Z L) as U0. rewrite V in U0.
    destruct (StackPort.launch _ _ U0) as [Q [D P]].
    pose proof (ordinary_after s O) as N.
    assert (A:v=step s Data mod Octets.radix (size (StackPort.slot (s SP)))).
    { rewrite <-D. symmetry. apply N.mod_small. exact (bound _ (proj1 N) Data). }
    assert (C:Peripheral.write (Snapshot.closed rom mut) snap (StackPort.slot (s SP)) v=
          Some (StackPort.added snap (s SP) v)).
    { change ((if s SP <? 65535 then Some (StackPort.added snap (s SP) v) else None) =
              Some (StackPort.added snap (s SP) v)). now rewrite (proj2 (N.ltb_lt _ _) L). }
    destruct (sending _ _ _ _ _ N Q eq_refl _ _ _ _ eq_refl eq_refl A C) as [G [T F]].
    split;[exact (Path.compose (pulse _ _ _ _ (proj1 (proj2 O)) eq_refl ltac:(discriminate)) G)|].
    split;[exact T|]. split;[exact F|exact P].
  Qed.
  Lemma fault s :
    completed s -> s Fault<>0 ->
    step s State=number Halt /\ step s Status=s Fault+1.
  Proof.
    intros O F. pose proof (bound _ (proj1 O) Fault) as B0. change (s Fault<4) in B0.
    split;rewrite read_step by reflexivity;
      rewrite (writeback _ _ O) by (try discriminate;reflexivity);
      unfold action;rewrite (proj2 (N.eqb_neq _ _) F);try reflexivity.
    change ((s Fault+1) mod 256=s Fault+1). apply N.mod_small;lia.
  Qed.
  Lemma exhaustion s :
    completed s -> s Fault=0 -> s SP=65535 ->
    step s State=number Halt /\ step s Status=9 /\ step s SP=s SP.
  Proof.
    intros O F L. repeat split;rewrite read_step by reflexivity;
      rewrite (writeback _ _ O) by (try discriminate;reflexivity);
      unfold action;rewrite F,N.eqb_refl;unfold execute,B.push;rewrite Cycle.if_run;
      change (truth (compute (Logic.full B.sp) s pins)) with (truth (flag (s SP =? 65535)));
      now rewrite L.
  Qed.
End NumericExit.
