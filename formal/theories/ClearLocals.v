(* SPDX-License-Identifier: Apache-2.0 *)
(* The clearing loop consumes exactly one private slot per iteration.
   On exhaustion previous clears persist. No packet wraps around to zero. *)
From Sable Require Export FrameClock Variables.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Retire BranchPrefix CallPrefix.
Module ClearLocals.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module F:=FrameClock.
  Definition increment := Logic.seqp
    [B.write Values (Logic.pad 16 B.sp) 7 (lit 64 0) Clear;
     put SP (Logic.inc B.sp); put Aux (Logic.dec B.idx)].
  Definition update (s:file) :=
    if s Aux =? 0 then Logic.goto Fetch else if s SP =? 65535 then B.trap 9 else increment.
  Lemma row s :
    ordinary s -> s State=number Clear -> M.row s (execute (update s) s pins).
  Proof.
    intros O S r E D. rewrite (M.phase _ _ O S ltac:(M.free_state) r E D).
    change (Cycle.controller (number Clear)) with C.clear_local.
    unfold execute,C.clear_local. rewrite !Cycle.if_run.
    change (compute (Logic.is B.idx 0) s pins) with (flag (s Aux =? 0)).
    change (compute (Logic.full B.sp) s pins) with (flag (s SP =? 65535)).
    rewrite !truth_flag. unfold update. now destruct (s Aux =? 0),(s SP =? 65535).
  Qed.
  Lemma more rom mut snap s :
    ordinary s -> s State=number Clear -> 0 < s Aux -> s SP<65535 ->
    let t:=StackPort.result s in
    path rom mut snap s 14 (StackPort.added snap (s SP) 0) t /\
    ordinary t /\ t State=number Clear /\ t SP=s SP+1 /\ t Aux=s Aux-1 /\ fixed s t.
  Proof.
    intros O S H L0 t. pose proof (row s O S) as J. unfold update in J.
    rewrite (proj2 (N.eqb_neq (s Aux) 0) ltac:(lia)),(proj2 (N.eqb_neq (s SP) 65535) ltac:(lia)) in J.
    destruct (M.write rom mut snap s Clear Values (s SP) 0 Clear O S ltac:(M.free_state) L0
      ltac:(unfold launched;M.fields J) ltac:(M.fields J)) as [T [O0 S0]].
    split;[exact T|]. split;[exact O0|]. split;[exact S0|].
    split.
    - change (step s SP=s SP+1). rewrite J by (try discriminate;reflexivity).
      change ((s SP+1) mod 65536=s SP+1). apply N.mod_small;lia.
    - split.
      + change (step s Aux=s Aux-1). rewrite J by (try discriminate;reflexivity).
        exact (R.dec 32 _ 1 (bound _ (proj1 O) Aux) ltac:(lia)).
      + apply (Retire.trans _ (step s));[M.fixed_row J|apply Retire.write].
  Qed.
  Fixpoint clear (snap:Snapshot.store) h (n:nat) :=
    match n with
    | O=>snap
    | S m=>clear (StackPort.added snap h 0) (h+1) m end.
  Definition cost n := (14*n+1)%nat.
  Definition end_state (t:file) (fits:bool) :=
    if fits then t State=number Fetch else t State=number Halt /\ t Status=9.
  Definition count h n := Nat.min n (N.to_nat (65535-h)).
  Definition fits h n := h+N.of_nat n <=? 65535.
  Theorem run n rom mut snap s :
    ordinary s -> s State=number Clear -> s Aux=N.of_nat n ->
    let k:=count (s SP) n in
    exists t,path rom mut snap s (cost k) (clear snap (s SP) k) t /\
      ordinary t /\ end_state t (fits (s SP) n) /\ t SP=s SP+N.of_nat k /\ fixed s t.
  Proof.
    revert s snap. induction n as [|n IH];intros s snap O0 S0 D k;
      pose proof (row _ O0 S0) as J;unfold update in J;
      pose proof (proj1 (R.values _ (proj1 O0))) as H.
    - change (s Aux=0) in D. rewrite D in J.
      destruct (M.single rom mut snap _ _ O0 S0 ltac:(M.free_state)) as [T W].
      exists (step s). split;[exact T|]. split;[exact W|].
      assert (G:fits (s SP) 0=true) by (unfold fits;apply N.leb_le;lia).
      rewrite G. split;[unfold end_state;M.fields J|].
      split;[rewrite N.add_0_r;M.fields J|M.fixed_row J].
    - rewrite Nat2N.inj_succ in D. rewrite (proj2 (N.eqb_neq (s Aux) 0) ltac:(lia)) in J.
      destruct (N.eqb_spec (s SP) 65535) as [L0|L0].
      + destruct (M.single rom mut snap _ _ O0 S0 ltac:(M.free_state)) as [T W].
        assert (K:k=O) by (unfold k,count;rewrite L0,Nat.min_r;lia).
        assert (G:fits (s SP) (S n)=false) by (unfold fits;apply N.leb_gt;lia).
        rewrite K,G. exists (step s). split;[exact T|]. split;[exact W|].
        split;[unfold end_state;M.fields J|]. split;[rewrite N.add_0_r;M.fields J|M.fixed_row J].
      + destruct (more rom mut snap s O0 S0 ltac:(lia) ltac:(lia)) as [T [W [G [Z [A0 F0]]]]].
        set (u:=StackPort.result s) in *.
        destruct (IH u (StackPort.added snap (s SP) 0) W G ltac:(lia)) as [t [B0 [O1 [K [X V]]]]].
        assert (K0:k=S (count (u SP) n)) by (unfold k,count;lia).
        assert (G0:fits (s SP) (S n)=fits (u SP) n) by
          (unfold fits;apply Bool.eq_true_iff_eq;rewrite !N.leb_le;lia).
        rewrite K0,G0. exists t. split.
        * replace (cost (S (count (u SP) n))) with (14+cost (count (u SP) n))%nat
            by (unfold cost;lia).
          cbn [clear]. replace (s SP+1) with (u SP) by lia.
          exact (join _ _ _ _ _ _ _ _ _ _ T B0).
        * split;[exact O1|]. split;[exact K|]. split;[lia|exact (Retire.trans _ _ _ F0 V)].
  Qed.

  Lemma contents snap h n r a :
    Snapshot.get (clear snap h n) r a=
      if ((r =? 2) && (h <=? a) && (a <? h+N.of_nat n))
      then Some 0 else Snapshot.get snap r a.
  Proof.
    revert snap h. induction n as [|n IH];intros snap h;cbn [clear].
    - destruct (N.eqb_spec r 2),(N.leb_spec h a),(N.ltb_spec a (h+N.of_nat 0));try reflexivity;lia.
    - rewrite IH.
      destruct (N.eqb_spec r 2) as [E|E];[subst|apply Snapshot.distinct;lia].
      cbn [andb]. destruct (N.eq_dec a h) as [A|A].
      + subst. rewrite N.leb_refl,(proj2 (N.leb_gt (h+1) h) ltac:(lia)),
          (proj2 (N.ltb_lt h (h+N.of_nat (S n))) ltac:(lia)). exact (Snapshot.written _ _ _ _).
      + unfold StackPort.added. rewrite Snapshot.distinct by lia.
        destruct (N.leb_spec (h+1) a),(N.leb_spec h a),(N.ltb_spec a (h+1+N.of_nat n)),
          (N.ltb_spec a (h+N.of_nat (S n)));try reflexivity;lia.
  Qed.
  Lemma zeros ts :
    length (n_zeros ts)=length ts /\ forall j v,nth_error (n_zeros ts) j=Some v -> Linear.raw v=0.
  Proof.
    induction ts as [|ty ts [E K]].
    - split;[reflexivity|intros [] v H;discriminate].
    - split;[exact (f_equal S E)|]. intros [|j] v H.
      + inversion H;subst. destruct ty;reflexivity.
      + exact (K _ _ H).
  Qed.
End ClearLocals.
