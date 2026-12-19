(* SPDX-License-Identifier: Apache-2.0 *)
(* The actual CPU and store protocol, starting with an arbitrary power-up
   state. All read snapshots and committed writes are part of the result. *)
From Sable Require Export Snapshot SampleImage.
From Coq Require Import List NArith ZArith Bool.
Import ListNotations Peripheral.
Module FullAdd.
  Local Open Scope N_scope.
  Definition io := Snapshot.closed SampleImage.bytes [].
  Definition pc := SampleImage.pc.
  Definition descriptor := 2^63 + pc.
  Definition init : Snapshot.store := [(0,0,0);(0,1,0);(6,0,descriptor)].
  Definition frame := 2^48.
  Definition memory : Snapshot.store :=
    [(2,0,42);(2,0,42);(2,1,2);(2,0,40);(3,0,frame)] ++ init.
  Definition word r a := Command r a 8 false.
  Definition value a := word 2 a.
  Definition code ofs op := Read (Command 1 (pc+ofs) 1 true) op.
  Definition arg ofs v := Read (Command 1 (pc+ofs) 1 false) v.
  Definition events :=
    [Read (word 0 0) 0; Read (word 0 1) 0; Read (word 6 0) descriptor;
     Write (word 3 0) frame; code 0 65; arg 1 40; Write (value 0) 40;
     code 2 65; arg 3 2; Write (value 1) 2; code 4 106;
     Read (value 1) 2; Read (value 0) 40; Write (value 0) 42;
     code 5 11; Read (word 3 0) frame; Read (value 0) 42; Write (value 0) 42].
  Definition result := Closed.Result memory 0 events 286.
  Definition fuel := 286%nat.
  Example execute :
    Closed.run io fuel init Idle PhysicalState.empty = Some result.
  Proof. vm_compute. reflexivity. Qed.
  Definition script delays := Closed.drive io fuel delays init Idle PhysicalState.empty.
  Definition accepts history := Closed.conversation io init Idle history.
  Local Opaque Processor.rule_step Processor.gate_step Closed.run Closed.gate_history
    io init result script.
  Theorem agrees :
    SampleImage.correct (Snapshot.data (Closed.state result) 2 0).
  Proof. exact SampleImage.exact_result. Qed.
  Theorem after_reset (b:Processor.bank) p :
    Mirror.sampled p RstN = 0 ->
    let h := Closed.gate_history (Processor.rule_step b p) in
    (forall ps z, accepts (h ps) z -> z = result) /\
    forall delays, accepts (h (script delays)) result.
  Proof.
    intros R h. unfold h,accepts.
    destruct (Closed.exact_run _ _ _ _ _ _ _ execute
      (PhysicalState.recovered b p R)) as [A B].
    split.
    - intros ps z. rewrite Closed.gates. exact (A ps z).
    - intro delays. rewrite Closed.gates. exact (B delays).
  Qed.
End FullAdd.
