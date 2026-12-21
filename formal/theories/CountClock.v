(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export ScanBits Predicate.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords.
Module CountClock.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module W:=WasmWord.
  Module P:=PermutationBits.
  Module S:=ScanBits.
  Definition key k := match k with S.Leading=>0 | S.Trailing=>1 | S.Population=>2 end.
  Definition op (w:bool) k := (if w then 121 else 103)+key k.
  Lemma size w k : wide (op w k)=w.
  Proof. destruct w,k;reflexivity. Qed.
  Lemma function w k : fn (op w k)=key k.
  Proof. destruct w,k;reflexivity. Qed.
  Lemma fp w k : floating (op w k)=false.
  Proof. destruct w,k;reflexivity. Qed.
  Lemma issued s w k :
    issue s -> s Op=op w k ->
    running (step s) CountBits /\ step s A=select w (s Data) /\
    step s Count=W.width w /\ step s Hits=0 /\ step s Fault=0.
  Proof.
    intros J E.
    assert (H:IntegerIssue.starting s) by (split;[exact J|rewrite E;apply fp]).
    assert (K:IntegerIssue.decode (s Op)=IntegerIssue.CountOnes)
      by (rewrite E;destruct w,k;reflexivity).
    pose proof (lhs s) as T. rewrite E,size in T.
    split;[apply arriving;[exact J|]|repeat split];
      rewrite (IntegerIssue.clock _ _ _ H K) by (try discriminate;reflexivity);
      try reflexivity;[exact T|].
    change ((if wide (s Op) then 64 else 32)=W.width w). rewrite E,size. reflexivity.
  Qed.
  Definition stopped : signal 1.
  Proof. let z:=eval unfold U.count_bits in U.count_bits in
    lazymatch z with either ?v _ _=>exact v end. Defined.
  Definition bump : signal 1.
  Proof. let z:=eval unfold U.count_bits in U.count_bits in
    lazymatch z with either _ _ (Logic.seqp [_;_;Logic.when_ ?v _])=>exact v end. Defined.
  Definition shifted : signal 64.
  Proof. let z:=eval unfold U.count_bits in U.count_bits in
    lazymatch z with either _ _ (Logic.seqp [_;put A ?v;_])=>exact v end. Defined.
  Lemma flags s w k :
    s Op=op w k ->
    truth (compute stopped s pins)=((s Count =? 0) || S.stop k (S.peek w k (s A))) /\
    truth (compute bump s pins)=S.hit k (S.peek w k (s A)).
  Proof.
    intro E.
    change (truth (N.lor (N.lor (flag (s Count =? 0))
      (N.land (flag (fn (s Op) =? 0)) (sign (wide (s Op)) (s A))))
      (N.land (flag (fn (s Op) =? 1)) (field 0 1 (s A))))=
       ((s Count =? 0) || S.stop k (S.peek w k (s A))) /\
      truth (N.lor (1-flag (fn (s Op) =? 2)) (field 0 1 (s A)))=
        S.hit k (S.peek w k (s A))).
    rewrite E,function,size,P.head,P.tail,Predicate.not_flag,!Addresses.and_flag,
      !Addresses.or_flag,!truth_flag.
    unfold S.peek,S.index. destruct k;cbn [S.high S.stop S.hit key];
      rewrite ?Z.sub_0_r,?orb_false_r;reflexivity || (split;reflexivity).
  Qed.
  Lemma shift s w k :
    backed s -> s Op=op w k -> compute shifted s pins=S.shift k (s A).
  Proof.
    intros B0 E. unfold shifted. rewrite Addresses.mux_run,Stages.shl,(Stages.shr _ _ B0).
    change (truth (compute (Logic.is I.fn 0) s pins)) with (truth (flag (fn (s Op) =? 0))).
    rewrite E,function,truth_flag. destruct k;reflexivity.
  Qed.

  Definition done_ s w k := (s Count =? 0) || S.stop k (S.peek w k (s A)).
  Lemma hardware s w k :
    running s CountBits -> s Op=op w k ->
    forall r,observation r=false -> r<>State -> r<>Done ->
    step s r=
      if done_ s w k then execute (both (put C (Logic.pad 57 (rd Hits))) (Logic.ngoto Finish)) s pins r
      else (if S.hit k (S.peek w k (s A)) then
              Mirror.run (put Hits (Logic.inc (rd Hits))) s pins r else fun n=>n)
            (execute (both U.tick (put A shifted)) s pins r).
  Proof.
    intros H E r R S0 D. rewrite (Stages.once _ _ _ H R S0 D).
    change (Cycle.operation (number CountBits)) with U.count_bits.
    unfold U.count_bits,execute,Logic.when_. cbn [Logic.seqp fold_right].
    rewrite !Cycle.if_run,!Cycle.both_run,!Cycle.if_run.
    destruct (flags _ _ _ E) as [X Y0]. unfold stopped in X. unfold bump in Y0.
    rewrite X,Y0. unfold done_. now destruct (S.hit k (S.peek w k (s A))).
  Qed.
  Lemma stop s w k :
    running s CountBits -> s Op=op w k -> done_ s w k=true ->
    running (step s) Finish /\ step s C=s Hits /\ step s Fault=s Fault.
  Proof.
    intros R E F. split;[apply (proceed _ _ _ R ltac:(discriminate))|split];
      rewrite (hardware _ _ _ R E),F by (try discriminate;reflexivity);reflexivity.
  Qed.
  Lemma continue s w k :
    running s CountBits -> s Op=op w k -> done_ s w k=false ->
    s Hits<64 -> 0 < s Count ->
    running (step s) CountBits /\ step s Count=s Count-1 /\
    step s A=S.shift k (s A) /\ step s Fault=s Fault /\
    step s Hits=s Hits+flag (S.hit k (S.peek w k (s A))).
  Proof.
    intros R E F B0 N. split;[apply (proceed _ _ _ R ltac:(discriminate))|repeat split];
      rewrite (hardware _ _ _ R E),F by (try discriminate;reflexivity);
      destruct (S.hit k (S.peek w k (s A)));try reflexivity;
      try exact (proj2 (proj2 (proj2 R)));try exact (Stages.tick _ (proj1 R) N);
      try exact (shift _ _ _ (proj1 R) E).
    - change ((s Hits+1) mod 128=s Hits+1). apply N.mod_small;lia.
    - exact (eq_sym (N.add_0_r _)).
  Qed.

  Lemma last s w k :
    running s CountBits -> s Op=op w k -> done_ s w k=true ->
    calculated s 2 (s Hits) (s Fault).
  Proof.
    intros R E F. pose proof (fire _ _ R) as J.
    destruct (stop _ _ _ R E F) as [G [A0 D]].
    refine (NumericPath.extend _ 1 _ 1 _ _ (tick J) _).
    apply NumWords.finish;[exact G| |exact D]. unfold result.
    rewrite A0,(frozen _ Op J eq_refl),E,fp,size. apply W.select.
    pose proof (Machine.bound _ (proj1 R) Hits) as H. change (s Hits<128) in H.
    destruct w;[change (s Hits<2^64)|change (s Hits<2^32)];lia.
  Qed.
  Lemma loop xs s w k :
    running s CountBits -> s Op=op w k ->
    S.live w k xs (s A) -> s Count=N.of_nat (seq.size xs) ->
    s Hits+s Count<=64 ->
    calculated s (seq.size xs+2) (s Hits+N.of_nat (S.count k xs)) (s Fault).
  Proof.
    revert s. induction xs as [|b xs IH];intros s R E L C0 H.
    - rewrite S.base,N.add_0_r. apply (last _ _ _ R E).
      unfold done_. now rewrite C0.
    - pose proof (S.observation _ _ _ _ _ L) as T.
      change (s Count=N.of_nat (S (seq.size xs))) in C0. rewrite Nat2N.inj_succ in C0.
      assert (D:done_ s w k=S.stop k b).
      { unfold done_. rewrite <-T. rewrite (proj2 (N.eqb_neq (s Count) 0) ltac:(lia)). reflexivity. }
      destruct (S.stop k b) eqn:K.
      + rewrite (S.done_ _ _ _ K),N.add_0_r.
        refine (DivPath.weaker _ 2 (seq.size (b::xs)+2) _ _ ltac:(lia) _).
        exact (last _ _ _ R E D).
      + pose proof (fire _ _ R) as J.
        destruct (continue _ _ _ R E D ltac:(lia) ltac:(lia)) as [G [N [X [F Y0]]]].
        rewrite <-T in Y0.
        destruct (S.hit k b) eqn:A0;
          pose proof (IH (step s) G ltac:(now rewrite (frozen _ Op J eq_refl))
            ltac:(rewrite X;exact (S.next _ _ _ _ _ L)) ltac:(lia)
            ltac:(unfold flag in Y0;lia)) as Q;
          rewrite (S.carry _ _ _ K),A0;
          rewrite <-F;refine (NumericPath.extend _ 1 _ (seq.size xs+2) _ _ (tick J) _);
          unfold flag in Y0;rewrite Y0 in Q.
        * rewrite Nat2N.inj_succ. replace (s Hits+N.succ (N.of_nat (S.count k xs))) with
            (s Hits+1+N.of_nat (S.count k xs)) by lia. exact Q.
        * now rewrite N.add_0_r in Q.
  Qed.

  Theorem counting w k a :
    NumericInstruction.refines (op w k) (NumericInstruction.one (W.val w a))
      (BI_unop (W.ty w) (S.code k)) (1+(N.to_nat (W.width w)+2))
      (NumericInstruction.ok (app_unop (S.code k) (W.val w a))).
  Proof.
    apply NumericInstruction.lift;
      [destruct w,k;reflexivity|destruct w,k;reflexivity|apply rs_unop|].
    intros s I E X _. change (s Data=W.raw w a) in X.
    destruct (issued _ _ _ I E) as [R [L [M [Y0 F]]]].
    rewrite X,(W.select _ _ (W.bound _ _)) in L.
    destruct (S.full w k a) as [U V].
    pose proof (P.positive w) as B0. unfold P.width in B0,U.
    assert (J:clocked s) by now left.
    pose proof (loop (S.stream w k a) (step s) w k R
      ltac:(now rewrite (frozen _ Op J eq_refl)) ltac:(now rewrite L) ltac:(lia) ltac:(lia)) as Q.
    rewrite Y0,F,N.add_0_l in Q.
    cbn [NumericInstruction.conforms]. rewrite S.operation,W.raw_pack.
    replace (N.to_nat (W.width w)) with (seq.size (S.stream w k a)) by lia.
    rewrite <-nat_N_Z,W.small;[exact (NumericPath.extend _ _ _ _ _ _ (tick J) Q)|].
    pose proof (S.bound k (S.stream w k a)). assert (64<W.modulus w) by (destruct w;reflexivity).
    apply N.le_lt_trans with 64;[|assumption].
    apply N2Z.inj_le. rewrite nat_N_Z. eapply Z.le_trans;[apply Nat2Z.inj_le;exact H|].
    rewrite <-U in B0. exact (proj2 B0).
  Qed.
End CountClock.
