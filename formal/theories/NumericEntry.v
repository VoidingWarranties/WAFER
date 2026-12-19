(* SPDX-License-Identifier: Apache-2.0 *)
(* The execution stream is decoded directly from its one-byte opcodes.
   The right operand arrives first. Unary instructions use it twice. *)
From Sable Require Export NumericExit.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Retire.
Module NumericEntry.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module D:=Logic.DecodeUnit.
  Definition unary x :=
    Choice.member x [69;80] || Choice.inside x 103 105 || Choice.inside x 121 123 ||
      Choice.inside x 139 145 || Choice.inside x 153 159 || negb (x <? 167).
  Lemma arity s :
    truth (compute D.unary s pins)=unary (s Op).
  Proof.
    unfold D.unary,Logic.opcodes,Logic.range. rewrite !Choice.either8,!Choice.zone,Addresses.any.
    change (compute (Logic.ge Logic.op 167) s pins) with (flag (negb (s Op <? 167))).
    now rewrite !Addresses.or_flag,truth_flag.
  Qed.
  Definition latch s := execute (put Op Logic.Bus.byte) s pins.
  Lemma prior rom s x a :
    Prefix.sees rom s x a -> Choice.classify x=Choice.Arithmetic ->
    Pop.prior s (Logic.encoded OperandR) (latch s).
  Proof.
    intros [_ S L <- P] K r. rewrite Cycle.engine_case,S.
    change (execute D.decode s pins r=
      run (Logic.Bus.pop OperandR) s pins r (latch s r)).
    rewrite Choice.class,(Choice.low _ L),K. reflexivity.
  Qed.
  Lemma frame_latch s : Pop.context s (latch s).
  Proof. unfold Pop.context. repeat split;reflexivity. Qed.
  Theorem fetch rom mut snap s x a b base v vs :
    at_pc rom snap s a base (v::vs) ->
    Reader.byte a=Some (x,b) -> Choice.classify x=Choice.Arithmetic ->
    exists t, path rom mut snap s 28 snap t /\
      ordinary t /\ t State=number OperandR /\ t Op=x /\ t Data=Linear.raw v /\
      t SP=base+N.of_nat (length vs) /\ t SP<65535 /\
      Operands.stack snap (t SP) vs /\ Pop.context s t /\ CodePort.located rom t b.
  Proof.
    intros [P H A] E K.
    destruct (Prefix.seen rom mut snap s a x b P E) as [u [T [V F]]].
    pose proof (Prefix.decode _ _ _ _ V) as S. pose proof (Prefix.normal _ _ _ _ V) as O.
    assert (U:u SP=s SP) by (apply F;reflexivity). rewrite <-U in A,H.
    destruct (Operands.popped _ _ _ _ A) as [L [R Z]].
    destruct (Pop.consume rom mut snap u Decode OperandR _ _ _ O S ltac:(discriminate)
      eq_refl ltac:(discriminate) (prior _ _ _ _ V K) eq_refl L R)
      as [G [N [Q [I [D W]]]]].
    set (t:=StackPort.loaded u (Linear.raw v)) in *.
    exists t. split;[exact (omit _ _ _ _ _ _ _ _ (Path.compose T G))|].
    split;[exact N|]. split;[exact Q|]. split.
    - exact (proj2 (Prefix.observed _ _ _ _ V)).
    - split;[exact D|].
      pose proof (bound _ (proj1 O) SP) as B. change (u SP<65536) in B.
      cbn [length] in H. rewrite Nat2N.inj_succ in H.
      rewrite I. unfold Pop.top. split;[lia|]. split;[lia|]. split;[exact Z|].
      split;[exact (Pop.trans _ _ _ (Pop.basic _ _ F) (Pop.lift _ _ _ W (frame_latch u)))|].
      destruct (Prefix.next _ _ _ _ V) as [C J].
      split;[exact C|rewrite (W PC eq_refl);exact J].
  Qed.

  Definition capture (s:file) r := if reg_eq_dec Y r then s Data else s r.
  Lemma decide s r :
    s State=number OperandR ->
    Cycle.engine s pins r =
      run (if unary (s Op) then Logic.goto Issue else Logic.Bus.pop OperandL)
        s pins r (capture s r).
  Proof.
    intro S. rewrite Cycle.engine_case,S.
    change (run (both (put Y Logic.x)
      (either D.unary (Logic.goto Issue) (Logic.Bus.pop OperandL))) s pins r (s r)=
      run (if unary (s Op) then Logic.goto Issue else Logic.Bus.pop OperandL)
        s pins r (capture s r)).
    rewrite Cycle.both_run,Cycle.if_run,arity. now destruct (unary _).
  Qed.
  Lemma latch_left s : s State=number OperandR -> unary (s Op)=false ->
    Pop.prior s (Logic.encoded OperandL) (capture s).
  Proof. intros S U r. now rewrite (decide _ _ S),U. Qed.
  Lemma save_right s : Pop.context s (capture s).
  Proof. unfold Pop.context. repeat split;reflexivity. Qed.
  Lemma begin_issue s (ph:phase) :
    ordinary s -> s State=number ph ->
    ((ph=OperandR /\ unary (s Op)=true) \/ ph=OperandL) ->
    NumericPath.issue (step s) /\ fixed s (step s) /\
    step s SP=s SP /\ step s Op=s Op /\ step s Data=s Data /\
    step s Y=(if number ph =? number OperandR then s Data else s Y).
  Proof.
    intros O S K.
    assert (I:s State<>number Issue) by (destruct K as [[-> _]| -> ];rewrite S;discriminate).
    assert (E:forall r,observation r=false -> r<>Done ->
      step s r=run (Logic.goto Issue) s pins r
        (if number ph =? number OperandR then capture s r else s r)).
    { intros r A B. rewrite read_step by exact A.
      rewrite (Cycle.run_idle s pins r (proj2 O) I eq_refl A).
      unfold Cycle.clear_done. destruct (reg_eq_dec Done r);[congruence|].
      destruct K as [[-> U]| -> ];[now rewrite (decide _ _ S),U|].
      rewrite Cycle.engine_case,S. reflexivity. }
    split;[split;[now apply normal|rewrite E;try discriminate;reflexivity]|].
    unfold fixed,Pop.context. repeat split;rewrite E by (try discriminate;reflexivity);
      destruct (number ph =? number OperandR);reflexivity.
  Qed.

  Record launched rom mut snap s n b base vs op x y t : Prop := {
    clocks : path rom mut snap s n snap t;
    active : NumericPath.issue t;
    instruction : t Op=op;
    lhs : t Data=x;
    rhs : t Y=y;
    space : t SP<65535;
    height : t SP=base+N.of_nat (length vs);
    below : Operands.stack snap (t SP) vs;
    preserved : Pop.context s t;
    location : CodePort.located rom t b
  }.
  Theorem one rom mut snap s a b base op v vs :
    at_pc rom snap s a base (v::vs) ->
    Reader.byte a=Some (op,b) -> Choice.classify op=Choice.Arithmetic -> unary op=true ->
    exists t, launched rom mut snap s 29 b base vs op (Linear.raw v) (Linear.raw v) t.
  Proof.
    intros P B K U.
    destruct (fetch rom mut snap s op a b base v vs P B K)
      as [z [T [O [S [X [V [H [F [A [G L]]]]]]]]]].
    destruct (begin_issue z OperandR O S ltac:(left;split;[reflexivity|now rewrite X]))
      as [I [W [R [Q [D J]]]]].
    exists (step z). constructor.
    - exact (join _ _ _ _ _ _ _ _ _ _ T (omit _ _ _ _ _ [] _ _
        (pulse _ _ _ _ S eq_refl ltac:(discriminate)))).
    - exact I.
    - now rewrite Q.
    - now rewrite D.
    - rewrite J. exact V.
    - now rewrite R.
    - now rewrite R.
    - now rewrite R.
    - exact (Pop.trans _ _ _ G (proj1 W)).
    - exact (located _ _ _ _ L W).
  Qed.

  Theorem two rom mut snap s a b base op x y vs :
    at_pc rom snap s a base (y::x::vs) ->
    Reader.byte a=Some (op,b) -> Choice.classify op=Choice.Arithmetic -> unary op=false ->
    exists t, launched rom mut snap s 43 b base vs op (Linear.raw x) (Linear.raw y) t.
  Proof.
    intros P B K U.
    destruct (fetch rom mut snap s op a b base y (x::vs) P B K)
      as [z [T [O [S [X [V [H [F [A [G L]]]]]]]]]].
    destruct (Operands.popped _ _ _ _ A) as [E [M J]].
    destruct (Pop.consume rom mut snap z OperandR OperandL _ _ _ O S ltac:(discriminate)
      eq_refl ltac:(discriminate) (latch_left _ S ltac:(now rewrite X)) eq_refl E M)
      as [T1 [O1 [S1 [F1 [D1 W1]]]]].
    set (u:=StackPort.loaded z (Linear.raw x)) in *.
    destruct (begin_issue u OperandL O1 S1 (or_intror eq_refl))
      as [I [W [R [Q [D D0]]]]].
    exists (step u). constructor.
    - exact (join _ _ _ _ _ _ _ _ _ _ T (omit _ _ _ _ _ _ _ _
        (Path.compose T1 (pulse _ _ _ _ S1 eq_refl ltac:(discriminate))))).
    - exact I.
    - rewrite Q,(W1 Op eq_refl). exact X.
    - now rewrite D.
    - rewrite D0. change (u Y=Linear.raw y). rewrite (W1 Y eq_refl). exact V.
    - rewrite R,F1. unfold Pop.top. lia.
    - rewrite R,F1. unfold Pop.top. cbn [length] in H. rewrite Nat2N.inj_succ in H. lia.
    - rewrite R,F1. exact J.
    - exact (Pop.trans _ _ _ G (Pop.trans _ _ _ (Pop.lift _ _ _ W1 (save_right z)) (proj1 W))).
    - refine (located _ _ _ _ _ W). split;[exact (proj1 L)|].
      rewrite (W1 PC eq_refl). exact (proj2 L).
  Qed.
End NumericEntry.
