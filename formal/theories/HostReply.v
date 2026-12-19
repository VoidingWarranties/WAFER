(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export Mailbox.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Retire BranchPrefix CallPrefix.
Module HostReply.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module D:=Mailbox.
  Module F:=FrameClock.
  Module U:=ReturnClock.
  Module T:=MoveTop.
  Definition answer (v:option value):=match v with None=>0|Some x=>Linear.raw x end.
  Lemma capture rom mut snap s v :
    ordinary s -> s State=number ImportCall -> Snapshot.get snap 10 (s Aux)=Some v -> v<2^64 ->
    let t:=StackPort.loaded s v in
    path rom mut snap s 14 snap t /\ ordinary t /\ t State=number ImportValue /\
    t Data=v /\ fixed s t.
  Proof.
    intros O S H L0 t. pose proof (M.phase _ _ O S ltac:(M.free_state)) as J.
    pose proof (normal _ O ltac:(now rewrite S)) as G.
    assert (A:launched (step s) (M.header Host) (s Aux) ImportValue) by
      (unfold launched;M.fields J).
    assert (E:Peripheral.read (Snapshot.closed rom mut) snap (D.command_for (s Aux))=Some (snap,v)).
    { change (option_map (fun n=>(snap,n)) (Snapshot.get snap 10 (s Aux))=Some (snap,v)).
      now rewrite H. }
    destruct (receiving _ _ _ _ _ G A eq_refl _ _ _ _ eq_refl eq_refl E L0)
      as [T0 [X [Y0 Q]]].
    split;[exact (omit _ _ _ _ _ _ _ _ (Path.compose (pulse _ _ _ _ S eq_refl ltac:(discriminate)) T0))|].
    split;[exact X|]. split;[exact Y0|]. split;[exact Q|].
    apply (Retire.trans _ (step s));[M.fixed_row J|apply Retire.read].
  Qed.
  Lemma refresh rom mut snap s n m :
    ordinary s -> s State=number ImportValue -> Launch.bounds snap n m ->
    exists t,path rom mut snap s 15 snap t /\ ordinary t /\ t State=number Return /\
      t Y=s Data /\ Launch.loaded t n m /\ t SP=s FP /\ t FP=s FP /\
      t BP=s BP /\ t CP=s CP /\ t PC=s PC.
  Proof.
    intros O S [H [K E]]. pose proof (M.phase _ _ O S ltac:(M.free_state)) as J.
    destruct (M.read rom mut snap s ImportValue Boot 1 (R.pair n m) Refresh O S ltac:(M.free_state)
      eq_refl (conj E (proj1 (Launch.fields _ _ H K))) ltac:(unfold launched;M.fields J))
      as [T0 [G [S0 D0]]].
    set (u:=StackPort.loaded s (R.pair n m)) in *.
    destruct (Launch.limits rom mut snap u false n m G S0 D0 H K)
      as [T1 [X [S1 [V [P0 [C0 [F0 [B0 [A [_ Y0]]]]]]]]]].
    exists (step u). split;[exact (join _ _ _ _ _ _ _ _ _ _ T0 T1)|].
    split;[exact X|]. split;[exact S1|]. split.
    - rewrite Y0. change (step s Y=s Data). M.fields J.
    - split;[exact V|]. rewrite P0,C0,F0,B0,A. repeat split;
        match goal with |- u ?r = ?v =>change (step s r=v) end;M.fields J.
  Qed.
  Theorem returned rom mut snap s v n m :
    ordinary s -> s State=number ImportCall -> Launch.bounds snap n m ->
    let out:=D.reply snap (s Aux) (answer v) in
    exists t,path rom mut out s 29 out t /\ ordinary t /\ t State=number Return /\
      t Y=answer v /\ Launch.loaded t n m /\ t SP=s FP /\ t FP=s FP /\
      t BP=s BP /\ t CP=s CP /\ t PC=s PC.
  Proof.
    intros O S [H [K E]] out.
    destruct (capture rom mut out s (answer v) O S (Snapshot.written _ _ _ _)
      ltac:(destruct v;[apply Operands.raw|reflexivity]))
        as [T0 [G [S0 [D0 [[C0 [F0 [B0 _]]] P0]]]]].
    assert (L0:Launch.bounds out n m)
      by (split;[exact H|split;[exact K|unfold out,D.reply;rewrite Snapshot.distinct by lia;exact E]]).
    destruct (refresh rom mut out _ _ _ G S0 L0) as [t [T1 [X [S1 W]]]].
    rewrite F0,B0,C0,P0,D0 in W.
    exists t. exact (conj (join _ _ _ _ _ _ _ _ _ _ T0 T1) (conj X (conj S1 W))).
  Qed.

  Definition cost (v:option value) := match v with None=>1%nat|Some _=>14%nat end.
  Definition room (s:file) v:=s FP + N.of_nat (length (T.vals v))<=65535.
  Lemma store rom mut snap t s c v :
    ordinary t -> t State=number Restore -> backed c -> t Data=U.word c (T.has v) ->
    t PC=0 -> t CP=c CP -> t FP=s FP -> t SP=s FP -> t Y=answer v ->
    F.limits s t -> room s v ->
    exists z,path rom mut snap t (cost v) (T.save snap (s FP) v) z /\
      ordinary z /\ z State=number Fetch /\ U.restored s c z /\
      z SP=s FP+N.of_nat (length (T.vals v)).
  Proof.
    intros O S A E H I X Y0 V W G. pose proof (U.row _ _ _ O S A E) as J.
    rewrite H in J. destruct (U.valid _ (T.has v) A) as [_ [P0 [F0 [_ B0]]]].
    rewrite <-E in P0,F0,B0.
    destruct v as [v|].
    - change (s FP+1<=65535) in G.
      assert (Q:M.row t (execute (Logic.seqp
        [put PC B.word;put SP B.fp;put FP (cut 32 16 Logic.x);put BP (cut 49 15 Logic.x);
         both (B.write Values (Logic.pad 16 B.sp) 7 Logic.y Fetch) (put SP (Logic.inc B.sp))]) t pins)).
      { intros r U0 D0. rewrite J by assumption.
        change (U.restore (0 =? 0) (T.has (Some v))) with (U.restore true true).
        unfold U.restore,execute. cbn [Logic.seqp fold_right]. rewrite !Cycle.both_run.
        unfold B.push. rewrite Cycle.if_run.
        change (compute (Logic.full B.sp) t pins) with (flag (t SP =? 65535)).
        rewrite (proj2 (N.eqb_neq (t SP) 65535) ltac:(lia)). reflexivity. }
      destruct (M.write rom mut snap t Restore Values (s FP) (Linear.raw v) Fetch O S
        ltac:(M.free_state) ltac:(change (s FP<65535);lia)
        ltac:(unfold launched;M.fields Q;exact Y0) ltac:(M.fields Q;exact V))
        as [T0 [G0 S0]].
      exists (StackPort.result t). split;[exact T0|]. split;[exact G0|]. split;[exact S0|].
      split.
      + refine (U.later _ _ _ _ _ (Retire.write t)).
        constructor;unfold F.limits in *;M.fields Q;try assumption;tauto.
      + change (step t SP=s FP+1). rewrite Q by (try discriminate;reflexivity).
        change ((t SP+1) mod 65536=s FP+1). rewrite N.mod_small;lia.
    - destruct (M.single rom mut snap _ _ O S ltac:(M.free_state)) as [T0 G0].
      exists (step t). split;[exact T0|]. split;[exact G0|]. split;[M.fields J|].
      split;[constructor;unfold F.limits in *;M.fields J;try assumption;tauto|].
      rewrite N.add_0_r. M.fields J. exact X.
  Qed.

  Theorem deliver rom mut snap s c v :
    ordinary s -> s State=number Return -> U.linked snap s c (T.has v) -> s PC=0 ->
    s SP=s FP -> s Y=answer v -> room s v ->
    exists z,path rom mut snap s (14+cost v) (T.save snap (s FP) v) z /\
      ordinary z /\ z State=number Fetch /\ U.restored s c z /\
      z SP=s FP+N.of_nat (length (T.vals v)).
  Proof.
    intros O S L0 H K V G. destruct (U.read rom mut snap _ _ _ O S L0)
      as [T0 [X [J [E [I [F0 [P0 [A [Y0 W]]]]]]]]].
    destruct (store rom mut snap _ s c v X J (proj1 L0) E (eq_trans A H) I F0
      (eq_trans P0 K) (eq_trans Y0 V) W G) as [z [T1 R0]].
    exists z. exact (conj (join _ _ _ _ _ _ _ _ _ _ T0 T1) R0).
  Qed.
  Theorem exhausted rom mut snap s c v :
    ordinary s -> s State=number Return -> U.linked snap s c (T.has v) -> s PC=0 ->
    s SP=s FP -> ~ room s v -> trapped rom mut snap s 15 9.
  Proof.
    intros O S L0 H K G. destruct (U.read rom mut snap _ _ _ O S L0)
      as [T0 [X [J [E [I [F0 [P0 [A [Y0 W]]]]]]]]].
    set (u:=U.lookup s (U.word c (T.has v))) in *.
    pose proof (U.row _ _ _ X J (proj1 L0) E) as Q.
    destruct (R.values _ (proj1 O)) as [_ D].
    destruct v as [v|];[change (~s FP+1<=65535) in G|change (~s FP+0<=65535) in G;lia].
    rewrite A,H in Q.
    exists (step u). split.
    - exact (join _ _ _ _ _ _ _ _ _ _ T0 (proj1 (M.single rom mut snap _ _ X J ltac:(M.free_state)))).
    - split;rewrite Q by (try discriminate;reflexivity);
        unfold U.restore,execute;cbn [T.has Logic.seqp fold_right N.eqb];
        rewrite !Cycle.both_run;unfold B.push;rewrite Cycle.if_run;
        change (compute (Logic.full B.sp) u pins) with (flag (u SP =? 65535));
        rewrite (proj2 (N.eqb_eq (u SP) 65535) ltac:(lia));reflexivity.
  Qed.
End HostReply.
