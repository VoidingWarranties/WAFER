(* SPDX-License-Identifier: Apache-2.0 *)
(* Non-vacuity at the tagged service boundary. The bytes of each public
   request and each response are part of the theorem statement. *)
From Sable Require Export StationWire BenchAdd BenchCounter BootAddition BootTrap.
From Coq Require Import List NArith.
Import ListNotations RamTurns.
Module StationDemo.
  Local Open Scope N_scope.
  Definition add:=Reply (Some ([97;100;100],[])) 0 (Some 42).
  Definition start:=Reply None 0 None.
  Definition next n:=Reply (Some ([110;101;120;116],[])) 0 (Some n).
  Definition fault:=Reply None 1 None.
  Theorem addition:StationWire.exercises SampleImage.bytes 470822 [add].
  Proof.
    assert (U:BenchDemo.usable SampleImage.bytes) by (vm_compute;now repeat split).
    pose proof (StationWire.build _ _ _ U
      BootAddition.add BootPaths.add_ready) as H.
    assert (E:map visible [(BootPaths.add,BootPaths.answer)]=[add]) by (vm_compute;reflexivity).
    now rewrite E in H.
  Qed.
  Theorem counter:StationWire.exercises BootCounter.bytes 834133 [start;next 42;next 43].
  Proof.
    assert (U:BenchDemo.usable BootCounter.bytes) by (vm_compute;now repeat split).
    pose proof (StationWire.build _ _ _ U BootCounter.prepared BenchCounter.run) as H.
    assert (E:map visible BenchCounter.calls=[start;next 42;next 43]) by (vm_compute;reflexivity).
    now rewrite E in H.
  Qed.
  Theorem trap:StationWire.exercises BootCases.trap 420321 [fault].
  Proof.
    assert (U:BenchDemo.usable BootCases.trap) by (vm_compute;now repeat split).
    pose proof (StationWire.build _ _ _ U BootTrap.trapping BootPaths.trap_ready) as H.
    assert (E:map visible [(BootPaths.start,BootPaths.fault)]=[fault]) by (vm_compute;reflexivity).
    now rewrite E in H.
  Qed.
  Lemma witness xs n rs:StationWire.exercises xs n rs ->
    forall q,exists ds ps u m last,StationWire.accepted xs q ds ps u m (image xs) rs last.
  Proof.
    intros K q.
    destruct (K q _ _ (Bench.available _) (StationWire.steady _)
      BenchCalls.immediate StationWire.prompt) as [ps [u [m [last [V _]]]]].
    exists (Bench.steady (N.to_nat n)),ps,u,m,last. exact V.
  Qed.
  Theorem live:forall q,exists ds ps u m last,StationWire.accepted BootCounter.bytes q ds ps u m
    (image BootCounter.bytes) [start;next 42;next 43] last.
  Proof. exact (witness _ _ _ counter). Qed.
End StationDemo.
