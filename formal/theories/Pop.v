(* SPDX-License-Identifier: Apache-2.0 *)
(* Generic operand pop. The consumer can simultaneously save an operand
   or install an opcode. A zero pointer traps before issuing a packet. *)
From WAFER Require Export Dispatch StackPort.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine.
Module Pop.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module B:=Logic.Bus.
  Definition context (s t:file) :=
    t CP=s CP /\ t FP=s FP /\ t BP=s BP /\ t Pages=s Pages /\ t MaxPages=s MaxPages.
  Lemma basic s t : CodePort.context s t -> context s t.
  Proof. intro F. repeat split;apply F;reflexivity. Qed.
  Lemma trans s t u : context s t -> context t u -> context s u.
  Proof.
    intros [C [F [B0 [P M]]]] [D [G [A [Q N]]]]. now rewrite C,F,B0,P,M in *.
  Qed.
  Definition unaffected r :=
    match r with
    | State|Header|Resume|Address|Data|Step|SP|Out|IO|OE|Done=>false
    | _=>true end.
  Definition prior (s:file) (q:signal 7) (f:file) :=
    forall r, Cycle.engine s pins r=run (B.pop_to q) s pins r (f r).
  Definition top (s:file) := s SP-1.
  Definition event a v := Read (StackPort.slot a) v.
  Lemma tos s : backed s -> s SP>0 -> compute B.tos s pins=top s.
  Proof.
    intros O L. pose proof (bound _ O SP) as U. change (s SP<65536) in U.
    change ((65536+s SP-1) mod 65536=s SP-1).
    replace (65536+s SP-1) with (s SP-1+1*65536) by lia.
    rewrite N.Div0.mod_add. apply N.mod_small. lia.
  Qed.
  Lemma enabled s q r d : s SP>0 ->
    run (B.pop_to q) s pins r d =
      run (both (B.launch low Values (Logic.pad 16 B.tos) (lit 3 7) (lit 64 0) q)
              (put SP B.tos)) s pins r d.
  Proof.
    intro L. unfold B.pop_to. rewrite Cycle.if_run.
    change (truth (compute (Logic.is B.sp 0) s pins)) with (truth (flag (s SP =? 0))).
    now rewrite truth_flag,(proj2 (N.eqb_neq (s SP) 0) ltac:(lia)).
  Qed.
  Lemma empty s q f : Cycle.normal s -> s State<>number Issue ->
    prior s q f -> s SP=0 ->
    step s State=number Halt /\ step s Status=9 /\ step s SP=f SP.
  Proof.
    intros N I E Z. unfold prior,B.pop_to in E.
    assert (R:forall r,Cycle.engine s pins r=run (B.trap 9) s pins r (f r)).
    { intro r. rewrite E,Cycle.if_run.
      change (truth (compute (Logic.is B.sp 0) s pins)) with (truth (flag (s SP =? 0))).
      now rewrite Z. }
    repeat split;rewrite read_step by reflexivity;
      rewrite (Cycle.run_idle s pins _ N I eq_refl),R by reflexivity;reflexivity.
  Qed.

  Lemma consume rom mut snap s (ph dest:phase) q f v :
    ordinary s -> s State=number ph -> number ph<>number Issue ->
    Cycle.bus (number ph)=false -> number ph<>number Halt ->
    prior s q f -> compute q s pins=number dest ->
    s SP>0 -> StackPort.on_stack snap (top s) v ->
    let t:=StackPort.loaded s v in
    Path.moves (Snapshot.closed rom mut) snap Idle s 14 [event (top s) v] snap Idle t /\
    ordinary t /\ t State=number dest /\ t SP=top s /\ t Data=v /\
    (forall r, unaffected r=true -> t r=f r).
  Proof.
    intros O S I U H P Q L A t.
    assert (K:s State<>17) by (rewrite S;exact I).
    assert (E:forall r,observation r=false -> r<>Done ->
      step s r=run (both (B.launch low Values (Logic.pad 16 B.tos) (lit 3 7) (lit 64 0) q)
              (put SP B.tos)) s pins r (f r)).
    { intros r B0 D. rewrite read_step by exact B0.
      rewrite (Cycle.run_idle s pins _ (proj2 O) K eq_refl B0),P,enabled by exact L.
      unfold Cycle.clear_done. destruct (reg_eq_dec Done r);congruence. }
    assert (G:launched (step s) 114 (top s) dest).
    { unfold launched. repeat split;rewrite E;try discriminate;try reflexivity.
      - exact (tos _ (proj1 O) L).
      - exact Q. }
    destruct (StackPort.pull rom mut snap s ph dest _ v O S I U H G A) as [C [N [F V]]].
    split;[exact C|]. split;[exact N|]. split;[exact F|]. split.
    - change (step s SP=top s). rewrite E;try discriminate;try reflexivity.
      exact (tos _ (proj1 O) L).
    - split;[exact V|]. intros r W.
      assert (D:t r=step s r) by (destruct r;try discriminate;reflexivity).
      rewrite D. rewrite E;destruct r;try discriminate;reflexivity.
  Qed.
  Lemma lift s t f :
    (forall r, unaffected r=true -> t r=f r) -> context s f -> context s t.
  Proof.
    intros E C. unfold context. rewrite !E by reflexivity. exact C.
  Qed.

  Lemma coded q (r:phase) :
    q = Logic.encoded r -> forall s, compute q s pins=number r.
  Proof. intros -> s. destruct r;reflexivity. Qed.
  Lemma direct c s mut snap (ph r:phase) v :
    ordinary s -> s State=number ph -> number ph<>number Issue ->
    Cycle.bus (number ph)=false -> number ph<>number Halt ->
    prior s (Logic.encoded r) s -> s SP>0 -> StackPort.on_stack snap (top s) v ->
    let t:=StackPort.loaded s v in
    Path.moves (Snapshot.closed c mut) snap Idle s 14 [event (top s) v] snap Idle t /\
    ordinary t /\ t State=number r /\ t SP=top s /\ t Data=v /\
    context s t /\ t Op=s Op /\ t PC=s PC /\ t Aux=s Aux.
  Proof.
    intros O S I B0 H E F A t.
    destruct (consume c mut snap s ph r _ _ _ O S I B0 H E
      (coded _ r eq_refl s) F A) as [G [N [D [L [R W]]]]].
    split;[exact G|]. split;[exact N|]. split;[exact D|]. split;[exact L|].
    split;[exact R|]. unfold context. repeat split;apply W;reflexivity.
  Qed.
End Pop.
