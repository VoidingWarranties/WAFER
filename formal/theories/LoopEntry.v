(* SPDX-License-Identifier: Apache-2.0 *)
(* The real loader hands off to a closed function that branches back
   to the body of its only loop. *)
From WAFER Require Export RapidCalls.
From Coq Require Import List NArith Strings.Byte.
Import ListNotations.
Module LoopEntry.
  Local Open Scope N_scope.
  Definition candidate:=Examples.spin.
  Definition entry:=Session.Request (Some [x78]) O [] None.
  Definition file:=BenchDemo.file candidate.
  Definition io:=BenchDemo.io candidate.
  Definition original:=BenchDemo.prepare candidate None entry.
  Definition start:=RamGuest.reset file None entry.
  Lemma permitted:Session.permitted file [] (BenchDemo.exports candidate) true entry.
  Proof. exact (proj1 (RamTurns.allowed candidate true (Some ([120],[])) entry ltac:(vm_compute;reflexivity))). Qed.
  Lemma use:BenchDemo.usable candidate.
  Proof. vm_compute;now repeat split. Qed.
  Theorem delivered:BootReplay.delivered candidate 0 [] 432726 1.
  Proof.
    pose proof (RapidBoot.certify (RapidBoot.Input candidate 0 [] 432726 1)
                  ltac:(vm_compute;reflexivity)) as C.
    exact (proj2 (proj2 (proj2 (proj2 C)))).
  Qed.
  Theorem sequence q ds:Bench.served (N.to_nat 432726) ds ->
    exists z v,BenchBoot.local candidate 432726 file (BenchDemo.exports candidate) q ds z v /\
      BenchCalls.interlock (Bench.approved v file) entry.
  Proof.
    intro H. destruct use as [B [F T]].
    destruct (BenchBoot.accepted _ _ _ _ (proj1 (BootReplay.small _) B)
      delivered T q ds H) as [z [v K]].
    exists z,v. split;[exact K|]. apply (BenchCalls.gap_ok _ _ _ _ _ _ permitted).
    exact (proj2 (proj2 (proj2 (proj2 K)))).
  Qed.
  Lemma representation:IndexRam.models start original.
  Proof.
    destruct (RapidCalls.allowed _ _ use delivered) as [T [B _]].
    exact (RamGuest.load candidate _ _ entry None None T B I).
  Qed.
End LoopEntry.
