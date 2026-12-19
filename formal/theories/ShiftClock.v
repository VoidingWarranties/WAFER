(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export ShiftBits DivPath.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords PermutationBits.
Module ShiftClock.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition key k := match k with
    | Shl=>13 | ShrS=>14 | ShrU=>15 | RotL=>16 | RotR=>17 end.
  Definition op (w:bool) k := (if w then 121 else 103)+key k.
  Lemma size w k : wide (op w k)=w.
  Proof. destruct w,k;reflexivity. Qed.
  Lemma function w k : fn (op w k)=key k.
  Proof. destruct w,k;reflexivity. Qed.
  Lemma fp w k : floating (op w k)=false.
  Proof. destruct w,k;reflexivity. Qed.
  Lemma amount s w :
    backed s -> wide (s Op)=w -> compute IntegerIssue.amount s pins=ShiftBits.amount w (s Y).
  Proof.
    intros B0 E.
    change (N.land (compute I.wide s pins) (field 5 1 (s Y))*32+field 0 5 (s Y)=
      ShiftBits.amount w (s Y)).
    rewrite (NumWords.width _ B0),E,low. destruct w.
    - change (N.land 1 ((s Y/32) mod 2)*32+s Y mod 32=s Y mod (32*2)).
      rewrite N.Div0.mod_mul_r.
      pose proof (N.mod_lt (s Y/32) 2 ltac:(lia)).
      destruct ((s Y/32) mod 2) as [|[z|z|]];try lia;rewrite N.add_comm;reflexivity.
    - reflexivity.
  Qed.
  Lemma issued s w k :
    issue s -> s Op=op w k ->
    running (step s) Shift /\ step s A=select w (s Data) /\
    step s Count=ShiftBits.amount w (s Y) /\ step s Fault=0.
  Proof.
    intros J E.
    assert (H:IntegerIssue.starting s) by (split;[exact J|rewrite E;apply fp]).
    assert (K:IntegerIssue.decode (s Op)=IntegerIssue.Shifting)
      by (rewrite E;destruct w,k;reflexivity).
    pose proof (amount _ w (proj1 (proj1 J)) ltac:(rewrite E;apply size)) as M.
    pose proof (lhs s) as T. rewrite E,size in T.
    split;[apply arriving;[exact J|]|repeat split];
      rewrite (IntegerIssue.clock _ _ _ H K) by (try discriminate;reflexivity);
      try reflexivity;[exact T|exact M].
  Qed.
  Definition value : signal 64.
  Proof.
    let z:=eval unfold U.shift in U.shift in
    lazymatch z with either _ _ (both _ (put A ?v))=>exact v end.
  Defined.
  Lemma direction s k : fn (s Op)=key k ->
    truth (compute U.left_dir s pins)=left k.
  Proof.
    intro E.
    change (truth (N.lor (flag (fn (s Op) =? 13))
      (N.lor (flag (fn (s Op) =? 16)) 0))=left k).
    rewrite E. destruct k;reflexivity.
  Qed.
  Lemma inputs s w k :
    wide (s Op)=w -> fn (s Op)=key k ->
    compute U.shift_in s pins=flag (r_in (width w) k (view (s A))) /\
    compute (band (Logic.is I.fn 16) U.hi) s pins=flag (l_in (width w) k (view (s A))).
  Proof.
    intros E F.
    change ((if truth (flag (fn (s Op) =? 14)) then sign (wide (s Op)) (s A)
             else N.land (flag (fn (s Op) =? 17)) (field 0 1 (s A)))=
        flag (r_in (width w) k (view (s A))) /\
      N.land (flag (fn (s Op) =? 16)) (sign (wide (s Op)) (s A))=
        flag (l_in (width w) k (view (s A)))).
    rewrite E,F,head,tail,truth_flag,!Addresses.and_flag. destruct k;split;reflexivity.
  Qed.

  Lemma slide_value s w k :
    s Op=op w k -> compute value s pins=slide w k (s A).
  Proof.
    intro P. assert (E:wide (s Op)=w) by (rewrite P;apply size).
    assert (F:fn (s Op)=key k) by (rewrite P;apply function).
    destruct (inputs s w k E F) as [D L].
    change ((if truth (compute U.left_dir s pins) then
      field 0 63 (s A)*2+compute (band (Logic.is I.fn 16) U.hi) s pins
      else if wide (s Op) then compute U.shift_in s pins*2^63+field 1 63 (s A)
      else compute U.shift_in s pins*2^31+field 1 31 (s A))=slide w k (s A)).
    rewrite (direction _ k F),E,D,L. unfold slide. destruct w,(left k);reflexivity.
  Qed.
  Definition mode s := if s Count =? 0 then Finish else Shift.
  Lemma clock s w k :
    running s Shift -> s Op=op w k ->
    running (step s) (mode s) /\ step s Fault=s Fault /\
    (s Count=0 -> step s C=s A) /\
    (0 < s Count -> step s A=slide w k (s A) /\ step s Count=s Count-1).
  Proof.
    intros H E.
    assert (G:forall r,observation r=false -> r<>State -> r<>Done ->
      step s r=if s Count =? 0 then
        execute (both (put C U.a) (Logic.ngoto Finish)) s pins r
      else execute (both U.tick (put A value)) s pins r).
    { intros r R S D. rewrite (Stages.once _ _ _ H R S D).
      change (Cycle.operation (number Shift)) with U.shift.
      unfold execute,U.shift. rewrite Cycle.if_run.
      change (truth (compute (Logic.is U.n 0) s pins)) with (truth (flag (s Count =? 0))).
      now rewrite truth_flag. }
    split;[apply (proceed _ _ _ H ltac:(discriminate))|repeat split;intros];
      rewrite G by (try discriminate;reflexivity);unfold mode;
      destruct (N.eqb_spec (s Count) 0);try lia;try reflexivity.
    - exact (proj2 (proj2 (proj2 H))).
    - exact (slide_value _ _ _ E).
    - exact (Stages.tick _ (proj1 H) ltac:(lia)).
  Qed.

  Lemma loop n s w k p f :
    running s Shift -> s Op=op w k -> s Count=N.of_nat n ->
    (0<=p)%Z -> agree (width w) (view (s A)) (pick (width w) k p f) ->
    exists t,moves s (n+1) t /\ running t Finish /\ t Fault=s Fault /\
      agree (width w) (view (t C)) (pick (width w) k (p+Z.of_N (s Count)) f).
  Proof.
    revert s p. induction n as [|n IH];intros s p H E X P G;
      destruct (clock _ _ _ H E) as [R [F [K T]]];pose proof (fire _ _ H) as J.
    - change (s Count=0) in X. unfold mode in R. rewrite X in R.
      exists (step s). split;[exact (tick J)|]. split;[exact R|]. split;[exact F|].
      rewrite (K X),X,Z.add_0_r. exact G.
    - rewrite Nat2N.inj_succ in X. unfold mode in R.
      rewrite (proj2 (N.eqb_neq (s Count) 0) ltac:(lia): (s Count =? 0)=false) in R.
      destruct (T ltac:(lia)) as [V D].
      destruct (IH _ (p+1)%Z R ltac:(now rewrite (frozen _ Op J eq_refl)) ltac:(lia)
        ltac:(lia) ltac:(rewrite V;apply cycle;assumption)) as [t [U0 [B0 [Y0 A0]]]].
      exists t. split;[exact (then_ (tick J) U0)|]. split;[exact B0|].
      rewrite Y0,F. split;[reflexivity|].
      replace (p+Z.of_N (s Count))%Z with (p+1+Z.of_N (step s Count))%Z by lia. exact A0.
  Qed.
  Definition cycles w y := (1+(N.to_nat (ShiftBits.amount w y)+1+1))%nat.
  Theorem shifting w k a b :
    NumericInstruction.refines (op w k)
      (NumericInstruction.two (W.val w a) (W.val w b))
      (BI_binop (W.ty w) (ShiftBits.code k)) (cycles w (W.raw w b))
      (NumericInstruction.ok (W.val w (ShiftBits.eval w k a b))).
  Proof.
    apply NumericInstruction.lift;[destruct w,k;reflexivity|destruct w,k;reflexivity|
      apply rs_binop_success;apply ShiftBits.wasm|].
    intros s I0 E X Y0. change (s Data=W.raw w a) in X. change (s Y=W.raw w b) in Y0.
    destruct (issued _ _ _ I0 E) as [R [L [M F]]].
    rewrite X,(W.select _ _ (W.bound _ _)) in L. rewrite Y0 in M.
    assert (J:clocked s) by now left. pose proof (frozen _ Op J eq_refl) as O0.
    destruct (loop (N.to_nat (ShiftBits.amount w (W.raw w b))) (step s) w k 0%Z
      (view (W.raw w a)) R ltac:(now rewrite O0) ltac:(now rewrite M,N2Nat.id)
      ltac:(lia) ltac:(rewrite L;apply zero)) as [t [Q [H [P V]]]].
    rewrite M,Z.add_0_l in V. pose proof (ShiftBits.bits w k a b) as Z0.
    assert (T:t C mod W.modulus w=W.raw w (ShiftBits.eval w k a b)).
    { apply equal;[apply W.bound|]. intros i A0. now rewrite (V _ A0),(Z0 _ A0). }
    cbn [NumericInstruction.conforms]. unfold cycles.
    refine (NumericPath.extend _ 1 _ _ _ _ (tick J) _).
    refine (NumericPath.extend _ _ _ 1 _ _ Q _).
    apply NumWords.finish;[exact H| |now rewrite P].
    unfold result. rewrite (carried _ _ _ Q Op eq_refl),O0,E,fp,size.
    rewrite W.truncate by exact (Machine.bound _ (proj1 H) C). exact T.
  Qed.
End ShiftClock.
