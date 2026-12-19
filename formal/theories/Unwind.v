(* SPDX-License-Identifier: Apache-2.0 *)
(* Resume in the caller after explicitly returning, taking a branch
   to the implicit label, or falling off the end of the body. *)
From Sable Require Export ReturnClock.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Retire BranchPrefix CallPrefix.
Module Unwind.
  Local Open Scope N_scope.
  Local Opaque step Clock.next observe.
  Module U:=ReturnClock.
  Module F:=FrameClock.
  Module T:=MoveTop.
  Lemma finish {M0} (io:port M0) snap s :
    s State=number Halt -> s Status<256 ->
    Closed.run io 1 snap Idle s=Some (Closed.finish snap (s Status)).
  Proof.
    intros S D. cbn [Closed.run]. rewrite (BusStep.status _ S).
    unfold respond. rewrite (proj2 (N.ltb_lt _ _) D).
    destruct (s Status =? 0) eqn:H;[apply N.eqb_eq in H;rewrite H;reflexivity|].
    reflexivity.
  Qed.
  Theorem stop rom mut snap s n out t :
    path rom mut snap s n out t -> t State=number Halt -> t Status<256 ->
    exists events,Closed.run (Snapshot.closed rom mut) (n+1) snap Idle s=
       Some (Closed.Result out (t Status) events (n+1)).
  Proof.
    intros [es E] H D. exists (es++[]). exact (Path.completes _ _ _ _ _ _ _ _ _ _ _ E
      (finish _ _ _ H D)).
  Qed.
  Theorem reported rom mut snap s n status :
    trapped rom mut snap s n status -> status<256 ->
    exists events,Closed.run (Snapshot.closed rom mut) (n+1) snap Idle s=
       Some (Closed.Result snap status events (n+1)).
  Proof. intros [t [T0 [H <-]]] D. exact (stop _ _ _ _ _ _ _ T0 H D). Qed.
  Lemma last rom mut snap s :
    ordinary s -> s State=number Fetch -> s CP=0 -> trapped rom mut snap s 1 0.
  Proof.
    intros O S H. exists (step s).
    split;[exact (proj1 (M.single rom mut snap _ _ O S ltac:(M.free_state)))|].
    pose proof (M.phase _ _ O S ltac:(M.free_state)) as J.
    split;rewrite J by (try discriminate;reflexivity);
      change (Cycle.controller (number Fetch)) with
        (either (Logic.is B.cp 0) (B.trap 0) (B.read_byte Decode));
      unfold execute;rewrite Cycle.if_run;
      change (compute (Logic.is B.cp 0) s pins) with (flag (s CP =? 0));
      rewrite H;reflexivity.
  Qed.

  Lemma complete rom mut snap s n out t :
    path rom mut snap s n out t ->
    ordinary t -> t State=number Fetch -> t CP=0 ->
    exists events, Closed.run (Snapshot.closed rom mut) (n+1+1) snap Idle s=
       Some (Closed.Result out 0 events (n+1+1)).
  Proof.
    intros T0 O S H. destruct (last rom mut out t O S H) as [z [T1 [A E]]].
    pose proof (stop _ _ _ _ _ _ _ (join _ _ _ _ _ _ _ _ _ _ T0 T1) A ltac:(lia)) as R0. now rewrite E in R0.
  Qed.
  Lemma pending rom mut snap s base v garbage n u b c :
    P.pending rom mut snap s base (T.vals v++garbage) n u b Return ->
    Reader.pc b<>0 -> s FP<=base -> U.linked snap s c (T.has v) ->
    exists t,path rom mut snap s (n+(14+T.cost v)) (T.save snap (s FP) v) t /\
      ordinary t /\ t State=number Fetch /\ U.restored s c t /\
      t SP=s FP+N.of_nat (length (T.vals v)).
  Proof.
    intros [T0 O S _ [X [V [W H]]] [_ J] Y0 K] D E [A [L B0]].
    rewrite app_length,Nat2N.inj_add in Y0.
    destruct (U.native_return rom mut snap u c v garbage O S
      (ltac:(split;[exact A|split;[lia|exact B0]])) ltac:(lia) K ltac:(lia)) as [t [T1 [O1 [S1 [G Z]]]]].
    rewrite V in T1,Z. destruct G as [C0 F0 P0 Q0 R0].
    exists t. split;[exact (join _ _ _ _ _ _ _ _ _ _ T0 T1)|].
    split;[exact O1|]. split;[exact S1|]. split;[|exact Z].
    constructor;try assumption. exact (F.limit_trans _ _ _ H R0).
  Qed.
  Theorem resume rom mut snap s base v garbage n u b c dest h vs :
    P.pending rom mut snap s base (T.vals v++garbage) n u b Return ->
    Reader.pc b<>0 -> s FP<=base -> U.linked snap s c (T.has v) ->
    c CP<>0 -> CodePort.located rom c dest ->
    s FP=h+N.of_nat (length vs) -> Operands.stack snap (s FP) vs ->
    exists t,path rom mut snap s (n+(14+T.cost v)) (T.save snap (s FP) v) t /\
      at_pc rom (T.save snap (s FP) v) t dest h (T.vals v++vs) /\
      U.restored s c t /\ Operands.intact snap (T.save snap (s FP) v) (s FP).
  Proof.
    intros A D E L H [V W] G K.
    destruct (pending _ _ _ _ _ _ _ _ _ _ _ A D E L) as [t [T0 [O [S [R0 Q]]]]].
    exists t. split;[exact T0|]. split;[|exact (conj R0 (T.intact _ _ _))].
    constructor.
    - constructor;[exact O|exact S|now rewrite (U.cp _ _ _ R0)|].
      split;[exact V|now rewrite (U.pc _ _ _ R0)].
    - rewrite Q,app_length,Nat2N.inj_add. lia.
    - rewrite Q. exact (T.pushed _ _ _ _ K).
  Qed.
  Definition deliver snap v := T.save snap 0 v.
  Theorem exit_call rom mut snap s base v garbage n u b c :
    P.pending rom mut snap s base (T.vals v++garbage) n u b Return ->
    Reader.pc b<>0 -> s FP=0 -> U.linked snap s c (T.has v) -> c CP=0 ->
    let clocks:=(n+(14+T.cost v)+1+1)%nat in
    exists events, Closed.run (Snapshot.closed rom mut) clocks snap Idle s=
      Some (Closed.Result (deliver snap v) 0 events clocks).
  Proof.
    intros A D E L H clocks.
    destruct (pending _ _ _ _ _ _ _ _ _ _ _ A D ltac:(lia) L) as [t [T0 [O [S [R0 Q]]]]].
    rewrite E in T0. exact (complete _ _ _ _ _ _ _ T0 O S (eq_trans (U.cp _ _ _ R0) H)).
  Qed.
  Theorem result snap v :
    Operands.stack (deliver snap v) (N.of_nat (length (T.vals v))) (T.vals v).
  Proof. destruct v;[split;[change (1>0);lia|split;[apply Snapshot.written|exact I]]|exact I]. Qed.
  Theorem fallthrough v f :
    let m:=N.to_nat (flag (T.has v)) in
    reduce_simple [AI_label m [] (T.values v)] (T.values v) /\
    reduce_simple [AI_local m f (T.values v)] (T.values v).
  Proof.
    intro m. exact (conj (@rs_label_const m [] _ (T.constant v))
      (@rs_local_const _ m f (T.constant v) (T.arity v))).
  Qed.
End Unwind.
