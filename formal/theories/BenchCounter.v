(* SPDX-License-Identifier: Apache-2.0 *)
(* A successful start changes a mutable global. Neither call to the
   same export may reinitialize the instance or rerun start. *)
From Sable Require Export BenchMeaning BootCounter.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Import BenchDemo.
Module BenchCounter.
  Local Open Scope N_scope.
  Local Notation xs:=BootCounter.bytes.
  Definition start:=Session.Request None O [] None.
  Definition next:=Session.Request (Some [Byte.x6e;Byte.x65;Byte.x78;Byte.x74]) 1 [] (Some T_i32).
  Definition initial:=response xs None start.
  Definition apply_to (z:Closed.result Snapshot.store):=
    match BatchRun.run (Protection.limited false (io xs)) 537
        (prepare xs (Some (Closed.state z)) next) Peripheral.Idle PhysicalState.empty with
    | Some y=>y|None=>Closed.finish [] 255 end.
  Definition first:=apply_to initial.
  Definition second:=apply_to first.
  Definition calls:=[(start,initial);(next,first);(next,second)].
  Definition global (t:Session.request*Closed.result Snapshot.store):=
    Snapshot.get (Closed.state (snd t)) 5 0.
  Lemma start_ok:Session.permitted (file xs) [] (exports xs) true start.
  Proof. split;[apply Nat.le_0_l|]. vm_compute. now repeat split. Qed.
  Lemma export_ok:Session.permitted (file xs) [] (exports xs) false next.
  Proof. split;[apply Nat.le_0_l|]. exists O. vm_compute. now split. Qed.
  Lemma run:sequence xs true None calls.
  Proof.
    apply BenchCalls.step.
    - exact start_ok.
    - apply recompute. vm_compute. reflexivity.
    - intro. split;vm_compute;[discriminate|auto].
    - apply BenchCalls.step.
      + exact export_ok.
      + apply recompute. vm_compute. reflexivity.
      + intro. split;vm_compute;[discriminate|auto].
      + apply BenchCalls.step.
        * exact export_ok.
        * apply recompute. vm_compute. reflexivity.
        * contradiction.
        * constructor. discriminate.
  Qed.
  Theorem session:BootReplay.delivered xs 0 [] 834133 1 ->
    BenchMeaning.verified xs 834133 calls 1%nat true.
  Proof.
    intro L. assert (U:usable xs) by (vm_compute;now repeat split).
    pose proof (end_to_end xs _ _ U L run) as Y.
    assert (S0:Binary.start (file xs)=Some (Exports.starts O)) by (vm_compute;reflexivity).
    assert (R:Session.released (file xs) calls=true) by (vm_compute;reflexivity).
    rewrite S0,R in Y. apply BenchMeaning.reductions;[exact Y|vm_compute;reflexivity].
  Qed.
  Theorem values:map global calls=[Some 41;Some 42;Some 43] /\
    map BenchMeaning.result calls=
      [[];Flow.stack [WasmPilot.i32 42];Flow.stack [WasmPilot.i32 43]] /\
    map (fun t=>Closed.status (snd t)) calls=[0;0;0] /\
    map (fun t=>Closed.clocks (snd t)) calls=[341%nat;537%nat;537%nat].
  Proof. vm_compute. now repeat split. Qed.
  Theorem complete:BenchMeaning.verified xs 834133 calls 1%nat true.
  Proof. exact (session BootCounter.prepared). Qed.
End BenchCounter.
