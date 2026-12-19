(* SPDX-License-Identifier: Apache-2.0 *)
(* Reset to the initial call. The same page register update is used
   after a host callback, including when it grew shared memory. *)
From Sable Require Export Unwind.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Retire BranchPrefix CallPrefix.
Module Launch.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module F:=FrameClock.
  Definition cleared:Processor.bank :=
    ContextEnv.(create) (V:=R) (fun r=>Bits.of_N (width r) 0).
  Lemma cold : ordinary empty /\ empty State=number Init.
  Proof. split;[split;[exists cleared|split]|];reflexivity. Qed.
  Definition bounds snap n m :=
    n<=m /\ m<=65536 /\ Snapshot.get snap 0 1=Some (R.pair n m).
  Lemma fields n m : n<=m -> m<=65536 ->
    R.pair n m<2^64 /\ field 0 17 (R.pair n m)=n /\ field 32 17 (R.pair n m)=m.
  Proof.
    intros L H. split;[apply R.cap;lia|]. unfold R.pair.
    rewrite NumWords.low. split.
    - change ((m*2^32+n) mod 131072=n). symmetry. apply N.mod_unique with (m*32768);lia.
    - change (((m*2^32+n)/2^32) mod 131072=m).
      replace ((m*2^32+n)/2^32) with m by (apply N.div_unique with n;lia).
      apply N.mod_small;lia.
  Qed.
  Definition loaded (s:file) n m := s Pages=n /\ s MaxPages=m.
  Definition rest (s t:file) := t PC=s PC /\ t CP=s CP /\ t FP=s FP /\ t BP=s BP /\
    t SP=s SP /\ t Aux=s Aux /\ t Y=s Y.
  Lemma limits rom mut snap s (first:bool) n m :
    ordinary s -> s State=number (if first then Limits else Refresh) ->
    s Data=R.pair n m -> n<=m -> m<=65536 ->
    path rom mut snap s 1 snap (step s) /\ ordinary (step s) /\
    step s State=number (if first then Call else Return) /\ loaded (step s) n m /\ rest s (step s).
  Proof.
    intros O S E H L. destruct (fields _ _ H L) as [_ [U V]].
    rewrite <-E in U,V. destruct first;
      destruct (M.single rom mut snap _ _ O S ltac:(M.free_state)) as [T G];
      (split;[exact T|split;[exact G|]]);
      pose proof (M.phase _ _ O S ltac:(M.free_state)) as J;
      change (Cycle.controller _) with C.limits in J;
      unfold C.limits,execute in J;cbn [Logic.seqp fold_right] in J;
      unfold loaded,rest;repeat split;rewrite J by (try discriminate;reflexivity);
      rewrite !Cycle.both_run,!Cycle.if_run,BusStep.phase,S;try reflexivity;try exact U;try exact V.
  Qed.

  Definition fresh (s:file) := s CP=0 /\ s BP=0 /\ s FP=0 /\ s SP=0 /\ s PC=0.
  Record header snap idx count n m : Prop := {
    low:idx<2^32;
    high:count<2^32;
    table:Snapshot.get snap 0 0=Some (R.pair idx count);
    limit:bounds snap n m
  }.
  Theorem entry rom mut snap idx count n m :
    header snap idx count n m ->
    exists t,path rom mut snap empty 29 snap t /\ ordinary t /\ t State=number Call /\
      t Aux=idx /\ fresh t /\ loaded t n m.
  Proof.
    intros [X Y0 T [H [L W]]]. destruct cold as [O S].
    pose proof (M.phase _ _ O S ltac:(M.free_state)) as J.
    assert (A:M.entry snap Boot 0 (R.pair idx count)) by (split;[exact T|exact (R.cap _ _ X Y0)]).
    destruct (M.read rom mut snap empty Init Boot 0 (R.pair idx count) Entry O S
      ltac:(M.free_state) eq_refl A ltac:(unfold launched;M.fields J)) as [T0 [G [S0 E]]].
    set (u:=StackPort.loaded empty (R.pair idx count)) in *.
    assert (Q:fresh u) by (unfold fresh;repeat split;match goal with
      |- u ?r = 0 => change (step empty r=0);M.fields J end).
    pose proof (M.phase _ _ G S0 ltac:(M.free_state)) as J0.
    assert (V:M.entry snap Boot 1 (R.pair n m)) by (split;[exact W|exact (proj1 (fields _ _ H L))]).
    destruct (M.read rom mut snap u Entry Boot 1 (R.pair n m) Limits G S0
      ltac:(M.free_state) eq_refl V ltac:(unfold launched;M.fields J0)) as [T1 [G1 [S1 E1]]].
    set (z:=StackPort.loaded u (R.pair n m)) in *.
    destruct (limits rom mut snap z true n m G1 S1 E1 H L)
      as [T2 [G2 [S2 [A2 [PC0 [C0 [F0 [B0 [P0 [A0 _]]]]]]]]]].
    exists (step z). split;[exact (join _ _ _ _ _ _ _ _ _ _ (join _ _ _ _ _ _ _ _ _ _ T0 T1) T2)|].
    split;[exact G2|]. split;[exact S2|]. split.
    - rewrite A0. change (step u Aux=idx). rewrite J0 by (try discriminate;reflexivity).
      change (field 0 32 (u Data)=idx). rewrite E. exact (proj1 (R.split_pair _ _ X Y0)).
    - split;[|exact A2]. unfold fresh. rewrite PC0,C0,F0,B0,P0.
      unfold fresh in Q. repeat split;match goal with
        |- z ?r=0 => change (step u r=0);rewrite J0 by (try discriminate;reflexivity);
           change (u r=0);tauto end.
  Qed.

  Theorem main rom mut snap idx count n m d xs ts i a :
    header snap idx count n m -> F.provided snap idx d ->
    F.args d=N.of_nat (length xs) -> F.locals d=N.of_nat (length ts) ->
    F.entry d=Reader.pc a -> CodePort.valid rom a -> Reader.pc a<>0 ->
    NativeCall.arguments snap 0 xs -> N.of_nat (length xs)+N.of_nat (length ts)<=65535 ->
    let out:=ClearLocals.clear (Snapshot.put snap 3 0 (R.frame 0 0 (F.result d) 0))
                     (N.of_nat (length xs)) (length ts) in
    exists t,path rom mut snap empty (29+(29+ClearLocals.cost (length ts))) out t /\
      at_pc rom out t a (t SP) [] /\ t CP=1 /\ t BP=1 /\ t FP=0 /\
      Variables.locals out t (t SP) (NativeCall.frame xs ts i) /\ loaded t n m /\
      ReturnClock.linked out t empty (F.result d).
  Proof.
    intros H D A L E V N0 K B0 out.
    destruct (entry rom mut snap _ _ _ _ H) as [s [T [O [S [X [[C0 [B1 [F0 [_ P0]]]] [Y0 Z]]]]]]].
    rewrite <-X in D. assert (U:F.height s d=N.of_nat (length xs)) by (unfold F.height;now rewrite C0).
    assert (Q:F.first s d=0) by (unfold F.first;rewrite U,A;lia).
    pose proof (NativeCall.enter rom mut snap s d xs ts i a O S D A L E V N0
      ltac:(now rewrite Q)) as W.
    unfold F.full in W. rewrite C0 in W. change (NativeCall.effect rom mut snap s d xs ts i a) in W.
    unfold NativeCall.effect in W. cbv zeta in W.
    assert (R0:ClearLocals.fits (F.height s d) (length ts)=true)
      by (unfold ClearLocals.fits;apply N.leb_le;lia).
    assert (R1:ClearLocals.count (F.height s d) (length ts)=length ts)
      by (unfold ClearLocals.count;apply Nat.min_l;lia).
    rewrite R0,R1,C0,Q in W. unfold NativeCall.after,F.make,F.saved in W.
    rewrite C0,P0,F0,B1,U in W. fold out in W.
    destruct W as [t [T0 [X1 [X2 [X3 [_ [[N1 N2] [Y1 [_ [A0 L0]]]]]]]]]].
    exists t. split;[exact (join _ _ _ _ _ _ _ _ _ _ T T0)|].
    split;[exact A0|]. split;[lia|]. split;[lia|]. split;[exact X3|].
    split;[exact L0|]. split;[unfold loaded;split;lia|].
    split;[exact (proj1 (proj1 cold))|]. split;[change (t BP=1);lia|exact Y1].
  Qed.
End Launch.
