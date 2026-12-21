(* SPDX-License-Identifier: Apache-2.0 *)
(* All fourteen load forms, including signed packed loads into i32. *)
From WAFER Require Export Payload.
From Coq Require Import Bool NArith List Lia.
Import ListNotations Words Mirror Payload.
Module LoadWord.
  Local Open Scope N_scope.
  Definition expression : signal 64.
  Proof.
    let e := eval unfold Logic.MemoryUnit.load in Logic.MemoryUnit.load in
    lazymatch e with Logic.Bus.push ?v => exact v end.
  Defined.
  Definition sign k extra v :=
    (if truth (field k 1 v) then white extra else 0)*modulus (S k)+field 0 (S k) v.
  Definition select op v :=
    if truth (flag (op =? 44)) then sign 7 24 v else
    if truth (flag (op =? 46)) then sign 15 16 v else
    if truth (flag (op =? 48)) then sign 7 56 v else
    if truth (flag (op =? 50)) then sign 15 48 v else
    if truth (flag (op =? 52)) then sign 31 32 v else v.
  Lemma formula s p : compute expression s p = select (s Op) (s Data).
  Proof. reflexivity. Qed.
  Lemma high k v : v < modulus (S k) ->
    truth (field k 1 v) = (modulus (S k) <=? 2*v).
  Proof.
    rewrite successor. intro L. unfold field,clip.
    assert (S:v/modulus k < modulus 1).
    { apply N.Div0.div_lt_upper_bound. now rewrite N.mul_comm. }
    rewrite N.mod_small by exact S. unfold truth. apply Bool.eq_true_iff_eq.
    rewrite negb_true_iff,N.eqb_neq,N.leb_le. split.
    - intro H. destruct (N.lt_ge_cases v (modulus k)); [now rewrite N.div_small in H|lia].
    - intro H. assert (1 <= v/modulus k).
      { apply N.div_le_lower_bound; [apply nz|lia]. } lia.
  Qed.
  Lemma signed k n j extra v : S k = (8*n)%nat -> j = (8*extra)%nat ->
    v < span n -> sign k j v = widened n extra v.
  Proof.
    intros E -> L. unfold sign,widened,span in *.
    rewrite high by (rewrite E;exact L). unfold white. rewrite E. f_equal.
    change ((v/1) mod modulus (8*n) = v). rewrite N.div_1_r. now apply N.mod_small.
  Qed.
  Lemma hardware l s p :
    s Op = opcode l -> s Data < span (bytes l) ->
    compute expression s p = widen l (s Data).
  Proof.
    intros O B. rewrite formula,O. cases l; try reflexivity;
    cbv [opcode select truth flag N.eqb Pos.eqb negb widen packed]; apply signed; try reflexivity; exact B.
  Qed.

  Definition pushes (s:file) (p:pins) (v:N) :=
    let next:=Clock.next s p in
    next State = number Head /\ next Address = s SP /\ next Header = 242 /\
    next Resume = number Fetch /\ next Data = v /\ next SP = s SP + 1.
  Lemma transition s p r :
    s State = number Load -> s SP < 65535 ->
    Cycle.engine s p r =
    run (both (Logic.Bus.write Values (Logic.pad 16 Logic.Bus.sp) 7 expression Fetch)
              (put SP (Logic.inc Logic.Bus.sp))) s p r (s r).
  Proof.
    intros S F. rewrite Cycle.engine_case,S.
    change (run (Logic.Bus.push expression) s p r (s r) =
      run (both (Logic.Bus.write Values (Logic.pad 16 Logic.Bus.sp) 7 expression Fetch)
              (put SP (Logic.inc Logic.Bus.sp))) s p r (s r)).
    apply Addresses.push_step. lia.
  Qed.
  Theorem result l bs s p :
    Cycle.normal s -> p RstN = 1 -> s State = number Load -> s SP < 65535 ->
    s Op = opcode l -> Datatypes.length bs = bytes l -> s Data = word bs ->
    pushes s p (Linear.raw (wasm_deserialise (extend l bs) (ty l))).
  Proof.
    intros N R S F O L V.
    pose proof (bound bs) as B. rewrite L,<-V in B.
    rewrite (read_spec _ _ L),<-V,<-(hardware _ _ p O B).
    assert (K:s State <> 17) by (rewrite S;discriminate).
    unfold pushes. repeat split; rewrite (Cycle.run_idle s p _ N K R) by reflexivity;
      rewrite (transition _ _ _ S F); try reflexivity.
    change ((s SP + 1) mod 65536 = s SP + 1). apply N.mod_small. lia.
  Qed.
  Theorem full s p :
    Cycle.normal s -> p RstN = 1 -> s State = number Load -> s SP = 65535 ->
    Clock.next s p State = number Halt /\ Clock.next s p Status = 9 /\
    Clock.next s p SP = s SP.
  Proof.
    intros N R S F. assert (K:s State <> 17) by (rewrite S;discriminate).
    assert (E:forall r,Cycle.engine s p r = run (Logic.Bus.trap 9) s p r (s r)).
    { intro r. rewrite Cycle.engine_case,S.
      change (run (Logic.Bus.push expression) s p r (s r) = run (Logic.Bus.trap 9) s p r (s r)).
      unfold Logic.Bus.push. rewrite Cycle.if_run.
      change (truth (compute (Logic.full Logic.Bus.sp) s p)) with (truth (flag (s SP =? 65535))).
      now rewrite F. }
    repeat split; rewrite (Cycle.run_idle s p _ N K R) by reflexivity;rewrite E;reflexivity.
  Qed.
End LoadWord.
