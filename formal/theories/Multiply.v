(* SPDX-License-Identifier: Apache-2.0 *)
(* The accumulator plus the product of the two working registers is
   invariant modulo 2^64. One multiplier bit is consumed every cycle. *)
From Sable Require Export Stages IntegerAdd.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath.
Module Multiply.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition update s := (s C+(if Stages.odd (s B) then s A else 0)) mod 2^64.
  Definition mode s := if s Count =? 1 then Finish else Product.
  Lemma hardware s :
    running s Product -> NumWords.floating (s Op)=false -> 0 < s Count ->
    running (step s) (mode s) /\
    step s A=s A*2 mod 2^64 /\ step s B=s B/2 /\ step s C=update s /\
    step s Count=s Count-1 /\ step s Fault=s Fault.
  Proof.
    intros R F L. pose proof (proj1 R) as O.
    assert (E:forall r,observation r=false -> r<>State -> r<>Done ->
       step s r=(if s Count =? 1 then
          Mirror.run (Logic.ngoto Finish) s pins r else fun v=>v)
          (execute (Logic.seqp [put C U.sum;put A (U.shl U.a);put B (U.shr U.b);U.tick]) s pins r)).
    { intros r X Y0 D. rewrite (Stages.once _ _ _ R X Y0 D).
      change (execute (Cycle.operation (number Product)) s pins r) with (execute U.product s pins r).
      unfold U.product,execute. rewrite Cycle.if_run.
      change (truth (compute (inv Logic.floating) s pins)) with
        (truth (1-compute Logic.floating s pins)).
      rewrite (NumWords.fp _ O),F. change (truth (1-flag false)) with true.
      cbn [Logic.seqp fold_right]. rewrite !Cycle.both_run. unfold Logic.when_. rewrite Cycle.if_run.
      change (truth (compute (Logic.is U.n 1) s pins)) with (truth (flag (s Count =? 1))).
      rewrite truth_flag. now destruct (s Count =? 1). }
    split.
    - apply (proceed _ _ _ R ltac:(discriminate)). rewrite E by (try discriminate;reflexivity).
      unfold mode. destruct (s Count =? 1);[reflexivity|exact (proj2 (proj2 (proj2 R)))].
    - repeat split;rewrite E by (try discriminate;reflexivity);
        destruct (s Count =? 1);try reflexivity;
        try exact (Stages.shl s U.a);try exact (Stages.shr s U.b O);
        try exact (Stages.tick s O L);
        change (compute U.sum s pins=update s);rewrite Carry.sum,(Carry.product s R);reflexivity.
  Qed.

  Definition invariant (s:file) := (s C+s A*s B) mod 2^64.
  Lemma progress s : running s Product -> NumWords.floating (s Op)=false -> 0 < s Count ->
    invariant (step s)=invariant s.
  Proof.
    intros R F L. destruct (hardware s R F L) as [_ [X [Y0 [Z _]]]].
    unfold invariant. rewrite X,Y0,Z. unfold update.
    rewrite N.Div0.add_mod_idemp_l,<-N.Div0.add_mod_idemp_r,
      N.Div0.mul_mod_idemp_l,N.Div0.add_mod_idemp_r.
    f_equal. pose proof (Stages.parity (s B)) as P.
    destruct (Stages.odd (s B));unfold flag in P;nia.
  Qed.
  Theorem loop n s :
    running s Product -> NumWords.floating (s Op)=false -> 0 < s Count ->
    s Count=N.of_nat n -> s B<2^s Count ->
    exists t, moves s n t /\ running t Finish /\ t C=invariant s /\ t Fault=s Fault.
  Proof.
    revert s. induction n as [|n IH];intros s R F L V B0.
    - change (s Count=0) in V. lia.
    - rewrite Nat2N.inj_succ in V. pose proof (fire _ _ R) as A0.
      pose proof (progress _ R F L) as J.
      destruct (hardware s R F L) as [H [X [Y0 [Z [Q D]]]]].
      assert (U:step s B<2^(N.of_nat n)).
      { rewrite Y0. apply N.Div0.div_lt_upper_bound.
        now rewrite V,N.pow_succ_r in B0 by lia. }
      unfold mode in H. destruct (s Count =? 1) eqn:M.
      + apply N.eqb_eq in M. assert (n=O) by lia. subst n.
        exists (step s). split;[exact (tick A0)|]. split;[exact H|]. split;[|exact D].
        rewrite <-J. unfold invariant. change (step s B<1) in U.
        assert (E:step s B=0) by lia. rewrite E,N.mul_0_r,N.add_0_r.
        symmetry. apply N.mod_small. exact (Machine.bound _ (proj1 H) C).
      + apply N.eqb_neq in M.
        destruct (IH (step s) H ltac:(now rewrite (frozen _ Op A0 eq_refl)) ltac:(lia) ltac:(lia)
          ltac:(replace (step s Count) with (N.of_nat n) by lia;exact U))
          as [t [W [K [G P]]]].
        exists t. split;[exact (then_ (tick A0) W)|]. split;[exact K|]. now rewrite G,P,J,D.
  Qed.

  Lemma issued s :
    IntegerIssue.starting s -> IntegerIssue.decode (s Op)=IntegerIssue.Multiply ->
    running (step s) Product /\ step s Fault=0 /\
    step s A=NumWords.select (NumWords.wide (s Op)) (s Data) /\
    step s B=NumWords.select (NumWords.wide (s Op)) (s Y) /\
    step s C=0 /\ step s Count=WasmWord.width (NumWords.wide (s Op)).
  Proof.
    intros O E. rewrite <-NumWords.lhs,<-NumWords.rhs.
    split;[apply arriving;[exact (proj1 O)|]|repeat split];
      rewrite (IntegerIssue.clock _ _ _ O E);try discriminate;reflexivity.
  Qed.
  Definition op (w:bool) := if w then 126 else 108.
  Definition cycles w := S (N.to_nat (WasmWord.width w)+1).
  Lemma calculated_mul w a b :
    a<WasmWord.modulus w -> b<WasmWord.modulus w ->
    contract (op w) a b (cycles w) (a * b mod WasmWord.modulus w) 0.
  Proof.
    intros L M s O K X Y0.
    assert (F:NumWords.floating (op w)=false) by (destruct w;reflexivity).
    assert (P:NumWords.wide (op w)=w) by (destruct w;reflexivity).
    assert (J:IntegerIssue.starting s) by (split;[exact O|now rewrite K]).
    destruct (issued _ J ltac:(rewrite K;destruct w;reflexivity))
      as [R [D [A0 [B0 [C0 N]]]]].
    rewrite K,P,X,(WasmWord.select _ _ L) in A0.
    rewrite K,P,Y0,(WasmWord.select _ _ M) in B0. rewrite K,P in N.
    assert (U:clocked s) by now left.
    destruct (loop (N.to_nat (WasmWord.width w)) (step s) R
      ltac:(now rewrite (frozen _ Op U eq_refl),K)
      ltac:(rewrite N;apply WasmWord.width_positive)
      ltac:(now rewrite N,N2Nat.id) ltac:(rewrite B0,N;exact M))
      as [t [Q [G [H E]]]].
    rewrite D in E. unfold invariant in H. rewrite A0,B0,C0,N.add_0_l in H.
    refine (NumericPath.extend _ _ _ _ _ _ (tick U) _).
    refine (NumericPath.extend _ _ _ 1 _ _ Q _).
    apply NumWords.finish;[exact G| |exact E].
    unfold NumWords.result.
    rewrite H,(carried _ _ _ Q Op eq_refl),(frozen _ Op U eq_refl),K,F,P.
    apply IntegerAdd.truncate64.
  Qed.

  Theorem multiplication w a b :
    NumericInstruction.refines (op w)
      (NumericInstruction.two (WasmWord.val w a) (WasmWord.val w b))
      (BI_binop (WasmWord.ty w) (Binop_i BOI_mul)) (cycles w)
      (NumericInstruction.ok (WasmWord.pack w
        (Z.of_N (WasmWord.raw w a*WasmWord.raw w b)))).
  Proof.
    apply NumericInstruction.lift;[destruct w;reflexivity|destruct w;reflexivity| |].
    - apply rs_binop_success. rewrite N2Z.inj_mul. destruct w;
        [now rewrite !WasmWord.raw64|now rewrite !WasmWord.raw32].
    - pose proof (calculated_mul w _ _ (WasmWord.bound w a) (WasmWord.bound w b)) as G.
      rewrite <-WasmWord.natural,<-WasmWord.raw_pack in G. exact G.
  Qed.
End Multiply.
