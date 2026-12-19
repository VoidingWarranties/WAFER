(* SPDX-License-Identifier: Apache-2.0 *)
(* Common stack-producing transition, including the pre-write halt at
   capacity. Every row in this family has the same observable packet. *)
From Sable Require Export Retire WasmWord.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Retire.
Module StackPut.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module B:=Logic.Bus.
  Definition prior (s:file) (x:signal 64) :=
    forall r,Cycle.engine s pins r=execute (B.push x) s pins r.
  Lemma effects s x f :
    ordinary s -> s State<>number Issue -> prior s x ->
    f=compute x s pins -> s SP<65535 ->
    LoadWord.pushes s pins f /\ fixed s (StackPort.result s).
  Proof.
    intros O I E -> L.
    assert (T:forall r,observation r=false -> r<>Done ->
       Clock.next s pins r=execute (B.push x) s pins r).
    { intros r V D. rewrite (Cycle.run_idle _ _ _ (proj2 O) I eq_refl V),E.
      unfold Cycle.clear_done. destruct (reg_eq_dec Done r);congruence. }
    split.
    - unfold LoadWord.pushes. repeat split;
        rewrite T by (try discriminate;reflexivity);unfold execute;
        rewrite (Addresses.push_step s _ _ _ ltac:(lia));try reflexivity.
      change ((s SP+1) mod 65536=s SP+1). apply N.mod_small;lia.
    - apply (Retire.trans _ (step s));[|apply Retire.write].
      apply Retire.unchanged. intros r R.
      rewrite read_step by (destruct r;try discriminate;reflexivity).
      rewrite T by (destruct r;try discriminate;reflexivity).
      unfold execute. rewrite (Addresses.push_step s _ _ _ ltac:(lia)).
      destruct r;try discriminate;reflexivity.
  Qed.
  Lemma full rom mut snap s (ph:phase) x :
    ordinary s -> s State=number ph -> number ph<>number Issue ->
    Cycle.bus (number ph)=false -> number ph<>number Halt ->
    prior s x -> s SP=65535 -> trapped rom mut snap s 1 9.
  Proof.
    intros O S I G X E L.
    exists (step s). split;[exact (omit _ _ _ _ _ _ _ _ (pulse _ _ _ _ S G X))|].
    split;rewrite read_step by reflexivity;
      rewrite (Cycle.run_idle _ pins _ (proj2 O) ltac:(rewrite S;exact I) eq_refl),E by reflexivity;
      unfold execute,B.push;rewrite Cycle.if_run;
      change (compute (Logic.full B.sp) s pins) with (flag (s SP =? 65535));
      rewrite L;reflexivity.
  Qed.
  Theorem write rom mut snap s (ph:phase) x v :
    ordinary s -> s State=number ph -> number ph<>number Issue ->
    Cycle.bus (number ph)=false -> number ph<>number Halt ->
    prior s x -> compute x s pins=v -> s SP<65535 ->
    let t:=StackPort.result s in
    path rom mut snap s 14 (StackPort.added snap (s SP) v) t /\
    ordinary t /\ t State=number Fetch /\ t SP=s SP+1 /\ fixed s t.
  Proof.
    intros O S I G X E V L t.
    destruct (effects s x v O ltac:(now rewrite S) E (eq_sym V) L) as [P Y0].
    destruct (StackPort.push rom mut snap s ph v O S I G X L P) as [A [H [K T]]].
    exact (conj (omit _ _ _ _ _ _ _ _ A) (conj H (conj K (conj T Y0)))).
  Qed.

  Record pending rom mut snap s (base:N) vs n t b (ph:phase) : Prop := {
    trace:path rom mut snap s n snap t;
    normal:ordinary t;
    phase_is:t State=number ph;
    live:s CP<>0;
    context:Pop.context s t;
    position:CodePort.located rom t b;
    height:t SP=base+N.of_nat (length vs);
    stack:Operands.stack snap (t SP) vs
  }.
  Definition retire rom mut snap s base vs n b v :=
    let h:=base+N.of_nat (length vs) in
    if h =? 65535 then trapped rom mut snap s (n+1) 9
    else exists t,successful rom mut snap s base (v::vs) (n+14)
      (StackPort.added snap h (Linear.raw v)) t b.
  Lemma reached rom mut snap s base vs n t b :
    pending rom mut snap s base vs n t b Fetch ->
    successful rom mut snap s base vs n snap t b.
  Proof.
    intros [P O S E K R G F]. split;[exact P|].
    split;[|split;[exact K|intros r a L D;reflexivity]].
    constructor;[constructor;[exact O|exact S|now rewrite (proj1 K)|exact R]|exact G|exact F].
  Qed.
  Theorem retire_value rom mut snap s base vs n t b ph x v :
    pending rom mut snap s base vs n t b ph ->
    number ph<>number Issue -> Cycle.bus (number ph)=false -> number ph<>number Halt ->
    prior t x -> compute x t pins=Linear.raw v ->
    retire rom mut snap s base vs n b v.
  Proof.
    intros [P O S E K R G F] I B0 H Y0 X.
    unfold retire. rewrite <-G. destruct (N.eqb_spec (t SP) 65535) as [L|L].
    - destruct (full rom mut snap _ _ _ O S I B0 H Y0 L) as [u [T Z]].
      exists u. split;[exact (join _ _ _ _ _ _ _ _ _ _ P T)|exact Z].
    - assert (V:t SP<65535) by
        (pose proof (bound _ (proj1 O) SP) as M;change (t SP<65536) in M;lia).
      destruct (write rom mut snap _ _ _ _ O S I B0 H Y0 X V) as [T [U [A0 [D J]]]].
      pose proof (Pop.trans _ _ _ K (proj1 J)) as K0.
      exists (StackPort.result t). split;[exact (join _ _ _ _ _ _ _ _ _ _ P T)|].
      split.
      + constructor.
        * constructor;[exact U|exact A0|now rewrite (proj1 K0)|exact (located _ _ _ _ R J)].
        * cbn [length]. rewrite Nat2N.inj_succ. lia.
        * rewrite D. apply Operands.pushed,F.
      + split;[exact K0|]. intros r a D0 Q. apply Operands.put;[exact D0|lia].
  Qed.
  Lemma pushed s : s State=number Push -> prior s Logic.x.
  Proof. intros S r. rewrite Cycle.engine_case,S. reflexivity. Qed.

  Lemma from_fetch rom mut snap s a base vs n t b ph :
    at_pc rom snap s a base vs ->
    path rom mut snap s n snap t ->
    ordinary t -> t State=number ph -> CodePort.located rom t b ->
    CodePort.context s t ->
    pending rom mut snap s base vs n t b ph.
  Proof.
    intros [P H Q] T O D K F. constructor;try assumption.
    - exact (Prefix.running _ _ _ P).
    - exact (Pop.basic _ _ F).
    - now rewrite (F SP eq_refl).
    - now rewrite (F SP eq_refl).
  Qed.
  Lemma decoded rom mut snap s a x b base vs :
    at_pc rom snap s a base vs -> Reader.byte a=Some (x,b) ->
    exists u,pending rom mut snap s base vs 14 u b Decode /\ Prefix.sees rom u x b.
  Proof.
    intros P E.
    destruct (Prefix.seen rom mut snap s a x b (Retire.position _ _ _ _ _ _ P) E)
      as [u [A [V G]]]. exists u. split;[|exact V].
    exact (from_fetch _ _ _ _ _ _ _ _ _ _ _ P (omit _ _ _ _ _ _ _ _ A)
      (Prefix.normal _ _ _ _ V) (Prefix.decode _ _ _ _ V) (Prefix.next _ _ _ _ V) G).
  Qed.
  Lemma leb rom mut snap s a x b z c base vs :
    at_pc rom snap s a base vs -> Reader.byte a=Some (x,b) ->
    Choice.classify x=Choice.Immediate -> LebRun.reads x b=Some (z,c) ->
    exists es t,LebRun.stream b c es /\
      pending rom mut snap s base vs (Prefix.cost es) t c States.Dispatch /\
      t Op=x /\ t Y=LebDigits.repr (2^64) z /\ t Aux=LebDigits.repr (2^32) z.
  Proof.
    intros P E K R.
    destruct (Prefix.decoded_integer rom mut snap s a x b z c (Retire.position _ _ _ _ _ _ P) E K R)
      as [es [t [A [T [O [D [X [Y0 [H [G F]]]]]]]]]].
    exists es,t. split;[exact A|]. split;[|auto].
    exact (from_fetch _ _ _ _ _ _ _ _ _ _ _ P (omit _ _ _ _ _ _ _ _ T) O D G F).
  Qed.
  Theorem index rom mut snap s a x b z c base vs :
    at_pc rom snap s a base vs -> Reader.byte a=Some (x,b) ->
    Choice.classify x=Choice.Immediate -> LebRun.reads x=Reader.leb false 32 ->
    Reader.u32 b=Some (z,c) ->
    exists es t,LebRun.stream b c es /\
      pending rom mut snap s base vs (Prefix.cost es) t c States.Dispatch /\
      t Op=x /\ t Aux=z /\ z<2^32.
  Proof.
    intros P E K R Z. destruct (Prefix.u32 _ _ _ Z) as [A [U G]]. rewrite <-R in A.
    destruct (leb rom mut snap s a x b _ c base vs P E K A) as [es [t [F [T [X [_ H]]]]]].
    exists es,t. rewrite G in H. auto.
  Qed.
End StackPut.
