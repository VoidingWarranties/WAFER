(* SPDX-License-Identifier: Apache-2.0 *)
(* The current frame's BP, not CP, determines the return record.
   A return from inside arbitrarily many labels discards them. *)
From WAFER Require Export NativeCall.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Retire BranchPrefix CallPrefix.
Module ReturnClock.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module F:=FrameClock.
  Module T:=MoveTop.
  Definition linked snap s caller (res:bool) :=
    backed caller /\ s BP=caller CP+1 /\
    Snapshot.get snap 3 (caller CP)=Some (R.frame (caller PC) (caller FP) res (caller BP)).
  Definition lookup (s:file) v:=StackPort.loaded s v.
  Definition word (caller:file) res:=R.frame (caller PC) (caller FP) res (caller BP).
  Lemma valid c res : backed c ->
    word c res<2^64 /\ field 0 32 (word c res)=c PC /\ field 32 16 (word c res)=c FP /\
    field 48 1 (word c res)=flag res /\ field 49 15 (word c res)=c BP.
  Proof.
    intro H. exact (R.frames _ _ _ _ (R.pc _ H) (proj2 (R.values _ H)) (proj2 (R.control _ H))).
  Qed.
  Lemma read rom mut snap s c res :
    ordinary s -> s State=number Return -> linked snap s c res ->
    let t:=lookup s (word c res) in
    path rom mut snap s 14 snap t /\ ordinary t /\ t State=number Restore /\
    t Data=word c res /\ t CP=c CP /\ t FP=s FP /\ t SP=s SP /\ t PC=s PC /\
    t Y=s Y /\ F.limits s t.
  Proof.
    intros O S [A [X E]] t.
    pose proof (M.phase _ _ O S ltac:(M.free_state)) as J.
    assert (D:compute (Logic.dec B.bp) s pins=c CP).
    { change (clip 15 (modulus 15+s BP-1)=c CP).
      rewrite (R.dec 15 (s BP) 1 (bound _ (proj1 O) BP) ltac:(lia)). lia. }
    assert (L:launched (step s) (M.header Control) (c CP) Restore) by
      (unfold launched;M.fields J;exact D).
    destruct (M.read rom mut snap s Return Control _ (word c res) _ O S ltac:(M.free_state)
      eq_refl (conj E (proj1 (valid _ _ A))) L) as [T0 [G [H Q]]].
    split;[exact T0|]. split;[exact G|]. split;[exact H|]. split;[exact Q|].
    unfold F.limits. repeat split;match goal with |- t ?r = ?v =>change (step s r=v) end;
      rewrite J by (try discriminate;reflexivity);try reflexivity;exact D.
  Qed.
  Definition restore (host res:bool) :=
    Logic.seqp [put PC B.word; put SP B.fp; put FP (cut 32 16 Logic.x); put BP (cut 49 15 Logic.x);
       if res then (if host then B.push Logic.y else B.read Values (Logic.pad 16 B.tos) 7 Push)
       else Logic.goto Fetch].
  Lemma row s c res :
    ordinary s -> s State=number Restore -> backed c -> s Data=word c res ->
    M.row s (execute (restore (s PC =? 0) res) s pins).
  Proof.
    intros O S A E r U D. rewrite (M.phase _ _ O S ltac:(M.free_state) r U D).
    change (Cycle.controller (number Restore)) with C.restore.
    unfold C.restore,restore,execute. cbn [Logic.seqp fold_right].
    rewrite !Cycle.both_run,!Cycle.if_run.
    change (compute (inv (Logic.atbit 48 Logic.x)) s pins) with (1-field 48 1 (s Data)).
    change (compute (Logic.is B.pc 0) s pins) with (flag (s PC =? 0)).
    destruct (valid _ res A) as [_ [_ [_ [F0 _]]]]. rewrite E,F0,truth_flag.
    destruct res,(s PC =? 0);reflexivity.
  Qed.

  Record restored s c t : Prop := {
    cp:t CP=c CP;
    fp:t FP=c FP;
    bp:t BP=c BP;
    pc:t PC=c PC;
    pages:F.limits s t
  }.
  Lemma later s c t u :
    restored s c t -> fixed t u -> restored s c u.
  Proof.
    intros [A X V L [K W]] [[I [B0 [D [G H]]]] P0].
    constructor;unfold F.limits;rewrite ?I,?B0,?D,?P0,?G,?H;auto.
  Qed.
  Lemma native t s c v :
    ordinary t -> t State=number Restore -> backed c -> t Data=word c (T.has v) ->
    t PC<>0 -> t CP=c CP -> t FP=s FP -> F.limits s t ->
    restored s c (step t) /\ step t SP=s FP /\ T.action t v.
  Proof.
    intros O S A E H I X W.
    pose proof (row _ _ _ O S A E) as J. rewrite (proj2 (N.eqb_neq _ _) H) in J.
    destruct (valid _ (T.has v) A) as [_ [U [V [_ K]]]]. rewrite <-E in U,V,K.
    split.
    - constructor;unfold F.limits in *;destruct (T.has v);
        M.fields J;try assumption;tauto.
    - split.
      + destruct (T.has v);M.fields J;exact X.
      + unfold T.action. destruct (T.has v);[intro L;unfold launched|];M.fields J.
        exact (Pop.tos _ (proj1 O) ltac:(lia)).
  Qed.
  Theorem native_return rom mut snap s c v vs :
    ordinary s -> s State=number Return -> linked snap s c (T.has v) -> s PC<>0 ->
    Operands.stack snap (s SP) (T.vals v++vs) ->
    s FP+N.of_nat (length (T.vals v))<=s SP ->
    exists t,path rom mut snap s (14+T.cost v) (T.save snap (s FP) v) t /\
      ordinary t /\ t State=number Fetch /\ restored s c t /\
      t SP=s FP+N.of_nat (length (T.vals v)).
  Proof.
    intros O S D H L K.
    destruct (read rom mut snap _ _ _ O S D) as [T0 [G [J [E [I [X [P0 [U [V W]]]]]]]]].
    destruct (native _ s c v G J (proj1 D) E ltac:(lia) I X W) as [Z [Y0 B0]].
    rewrite <-P0 in L,K.
    destruct (T.transfer rom mut snap _ _ _ _ _ G J ltac:(M.free_state) L Y0 K B0)
      as [t [T1 [O1 [S1 [F1 K1]]]]].
    exists t. split;[exact (join _ _ _ _ _ _ _ _ _ _ T0 T1)|].
    exact (conj O1 (conj S1 (conj (later _ _ _ _ Z F1) K1))).
  Qed.
End ReturnClock.
