(* SPDX-License-Identifier: Apache-2.0 *)
(* The numeric unit runs only after all operands have arrived. Its cycles
   leave the architectural registers and memory interface quiescent. *)
From WAFER Require Export Retire.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine.
Module NumericPath.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module U:=Logic.Numeric.
  Definition issue s := ordinary s /\ s State=number Issue.
  Definition running (s:file) (mode:arithmetic) :=
    backed s /\ s State=number Execute /\ s Done=0 /\ s NState=number mode.
  Definition completed (s:file) :=
    backed s /\ s State=number Execute /\ s Done=1 /\ s NState=0.
  Definition clocked s := issue s \/ exists mode, running s mode.
  Definition held r :=
    match r with Op|SP|PC|CP|FP|BP|Pages|MaxPages|Data|Y => true | _=>false end.
  Lemma valid s : clocked s -> backed s.
  Proof. intros [[[B _] _]|[p [B _]]];exact B. Qed.
  Lemma not_bus s : clocked s -> Cycle.bus (s State)=false /\ s State<>number Halt.
  Proof. intros [[_ S]|[p [_ [S _]]]];rewrite S;split;[reflexivity|discriminate|reflexivity|discriminate].
  Qed.
  Lemma engine s r : clocked s ->
    Cycle.engine s pins r = if reg_eq_dec State r then number Execute else s r.
  Proof.
    intros [[[_ [_ D]] S]|[p [_ [S [D _]]]]];rewrite Cycle.engine_case,S.
    - destruct r;reflexivity.
    - change (run Logic.DecodeUnit.execute s pins r (s r)=
             if reg_eq_dec State r then number Execute else s r).
      unfold Logic.DecodeUnit.execute,Logic.when_. rewrite Cycle.if_run.
      change (truth (compute (rd Done) s pins)) with (truth (s Done)).
      rewrite D. destruct r;try reflexivity;exact S.
  Qed.
  Lemma numeric s r : clocked s -> observation r=false -> r<>State ->
    step s r=execute U.cycle s pins r.
  Proof.
    intros A E D. rewrite (read_step s r E),Cycle.split,E,(engine _ _ A).
    destruct (reg_eq_dec State r);[congruence|reflexivity].
  Qed.

  Lemma immutable r : held r=true -> original U.cycle r=None.
  Proof. intro H. destruct r;try discriminate;reflexivity. Qed.
  Theorem frozen s r : clocked s -> held r=true -> step s r=s r.
  Proof.
    intros A H. rewrite numeric;[|exact A|destruct r;try discriminate;reflexivity|
      intro E;subst;discriminate].
    exact (untouched _ _ _ _ (valid _ A) (immutable _ H)).
  Qed.
  Lemma controller s : clocked s -> step s State=number Execute.
  Proof.
    intro A. rewrite read_step by reflexivity. rewrite Cycle.split,(engine _ _ A).
    change (run U.cycle s (sampled Closed.idle) State (number Execute)=number Execute).
    destruct (valid _ A) as [b <-]. rewrite convert.
    change (number Execute) with (Mirror.numeric (blank b) Closed.idle
      (Hardware.lit 7 (number Execute))) at 1.
    rewrite <-implements. reflexivity.
  Qed.
  Lemma micro s r (p:arithmetic) : clocked s -> s NState=number p ->
    observation r=false -> r<>State ->
    step s r=run (Cycle.operation (number p)) s pins r (Cycle.clear_done r (s r)).
  Proof.
    intros A N E D. rewrite (numeric _ _ A E D).
    change (Cycle.arithmetic_step s pins r (s r) =
      run (Cycle.operation (number p)) s pins r (Cycle.clear_done r (s r))).
    now rewrite Cycle.arithmetic_case,N.
  Qed.

  Lemma fire s p : running s p -> clocked s.
  Proof. intro A. right. now exists p. Qed.
  Lemma run s p r : running s p -> observation r=false -> r<>State ->
    step s r=Mirror.run (Cycle.operation (number p)) s pins r (Cycle.clear_done r (s r)).
  Proof. intro A. apply micro;[exact (fire _ _ A)|exact (proj2 (proj2 (proj2 A)))]. Qed.
  Lemma schedule s : clocked s -> backed (step s) /\ step s State=number Execute.
  Proof. intro A. split;[exact (typed s Closed.idle (valid _ A))|exact (controller _ A)]. Qed.
  Lemma dispatched s (p:arithmetic) :
    clocked s -> step s Done=0 -> step s NState=number p -> running (step s) p.
  Proof.
    intros A D N. destruct (schedule _ A) as [B S].
    split;[exact B|]. split;[exact S|now split].
  Qed.
  Inductive moves : file -> nat -> file -> Prop :=
    | empty s : moves s 0 s
    | tick s : clocked s -> moves s 1 (step s)
    | then_ s n t k u : moves s n t -> moves t k u -> moves s (n+k) u.
  Arguments tick {s}.
  Arguments then_ {s n t k u}.
  Lemma carried s n t : moves s n t -> forall r, held r=true -> t r=s r.
  Proof.
    intro P. induction P;intros r H0;[reflexivity|exact (frozen _ _ H H0)|].
    now rewrite IHP2,IHP1.
  Qed.
  Lemma internal s n t : moves s n t ->
    forall M (io:port M) m,
    Path.moves io m Idle s n [] m Idle t.
  Proof.
    intro P. induction P;intros M io m.
    - exact Path.empty.
    - destruct (not_bus _ H) as [N K]. apply Path.internal;[exact N|exact K|reflexivity].
    - exact (Path.compose (IHP1 _ io m) (IHP2 _ io m)).
  Qed.
  Lemma preserved s n t : moves s n t -> Retire.fixed s t /\ t SP=s SP.
  Proof.
    intro P. split;[apply Retire.unchanged;intros r R;apply (carried _ _ _ P);
      destruct r;try discriminate;reflexivity|exact (carried _ _ _ P SP eq_refl)].
  Qed.
  Lemma finish s :
    running s Finish ->
    completed (step s) /\ step s C=s C /\ step s Fault=s Fault.
  Proof.
    intro A. destruct (schedule _ (fire _ _ A)) as [B S].
    unfold completed. split;[split;[exact B|split;[exact S|split]]|split];
      rewrite (run _ _ _ A);try discriminate;reflexivity.
  Qed.

  Lemma idle_done (p:arithmetic) : p<>Finish ->
    original (Cycle.operation (number p)) Done=None.
  Proof. intro X. destruct p;try contradiction;reflexivity. Qed.
  Lemma operating s (p:arithmetic) :
    clocked s -> s NState=number p -> p<>Finish -> step s Done=0.
  Proof.
    intros A N D. rewrite (micro s Done p A N eq_refl ltac:(discriminate)).
    destruct (valid _ A) as [b <-]. rewrite convert.
    change (Mirror.run (Cycle.operation (number p)) (saved (blank b)) (sampled Closed.idle) Done
      (Mirror.numeric (blank b) Closed.idle (Hardware.lit 1 0)) = 0).
    rewrite <-implements. unfold effect. now rewrite (idle_done p D).
  Qed.
  Lemma proceed s p (q:arithmetic) :
    running s p -> p<>Finish -> step s NState=number q -> running (step s) q.
  Proof.
    intros R D. apply dispatched;[exact (fire _ _ R)|].
    exact (operating s p (fire _ _ R) (proj2 (proj2 (proj2 R))) D).
  Qed.
  Lemma unchanged s p r :
    running s p -> observation r=false -> r<>State -> r<>Done ->
    original (Cycle.operation (number p)) r=None -> step s r=s r.
  Proof.
    intros A E F D U. rewrite (run _ _ _ A E F). unfold Cycle.clear_done.
    destruct (reg_eq_dec Done r);[congruence|].
    exact (untouched _ _ _ _ (proj1 A) U).
  Qed.
  Lemma arriving s p :
    issue s -> step s NState=number p -> running (step s) p.
  Proof.
    intro A. apply dispatched;[now left|].
    exact (operating s States.Idle (or_introl A) (proj1 (proj2 (proj1 A))) ltac:(discriminate)).
  Qed.

  (* A bounded internal segment up to, and including, the Finish clock.
     The separate architectural writeback clock consumes Done. *)
  Definition calculated s limit v f :=
    exists n t, (n<=limit)%nat /\ moves s n t /\ completed t /\
      compute U.result t pins=v /\ t Fault=f.
  Definition contract op x y limit v f :=
    forall s, issue s -> s Op=op -> s Data=x -> s Y=y -> calculated s limit v f.
  Lemma extend s n t limit v f :
    moves s n t -> calculated t limit v f -> calculated s (n+limit) v f.
  Proof.
    intros A [k [u [L [B Q]]]]. exists (n+k)%nat,u.
    split;[lia|]. split;[exact (then_ A B)|exact Q].
  Qed.
  Lemma relax s limit limit' v f :
    calculated s limit v f -> (limit<=limit')%nat -> calculated s limit' v f.
  Proof. intros [n [t [L B]]] K. exists n,t. split;[lia|exact B]. Qed.
End NumericPath.
