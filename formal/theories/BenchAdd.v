(* SPDX-License-Identifier: Apache-2.0 *)
(* Pin-level evidence and Wasm results refer to the same stores. *)
From Sable Require Export BenchMeaning BootPaths BootCases.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Import BenchMeaning BootPaths.
Module BenchAdd.
  Local Open Scope N_scope.
  Local Notation xs:=SampleImage.bytes.
  Local Notation b:=(BenchDemo.file xs).
  Local Notation ts:=[(add,answer)].
  Local Notation h:=ClosedSource.E.host_instance.
  Local Notation E:=ClosedSource.E.host_function_eqType.
  Local Notation s:=empty_store_record.
  Lemma history:verified xs 470822 ts O true.
  Proof. apply reductions;[exact (proj1 addition)|vm_compute;reflexivity]. Qed.
  Lemma result:exit add answer=Flow.stack [WasmPilot.i32 42].
  Proof. vm_compute. reflexivity. Qed.
  Lemma entry:Session.address s b [] add=O.
  Proof. vm_compute. reflexivity. Qed.
  Theorem full:
    forall a ds delay,Bench.served (N.to_nat 470822) ds -> BenchCalls.fair delay ->
    exists z v last t,
      BenchBoot.local xs 470822 b (BenchDemo.exports xs) a ds z v /\
      BenchDemo.wires xs delay O None (Bench.approved v b) ts last /\
      Session.selected s b [] add /\
      (forall f,@reduce_trans E h (tt,Publication.commit s [] xs 0 [] z,f,Initial.begin_at [] O)
        (tt,t,f,Flow.stack [WasmPilot.i32 42])) /\
      Closed.status answer=0 /\ Closed.clocks answer=286%nat /\
      Closed.log answer=FullAdd.events /\ Snapshot.get (Closed.state answer) 2 0=Some 42 /\
      Bench.published last true.
  Proof.
    intros a ds delay Q W.
    destruct (history a ds delay Q W) as [z [v [last [u [B [G [R [_ P]]]]]]]].
    destruct (head _ _ _ _ _ _ R) as [t [[J H] _]]. rewrite entry,result in H.
    destruct (proj2 addition) as [K [Z [F V]]].
    exists z,v,last,t. exact (conj B (conj G (conj J (conj H (conj Z (conj K (conj F (conj V P)))))))).
  Qed.
  Theorem started:verified BootCases.normal 399966 chain 1%nat true /\
    map BenchMeaning.result chain=[[];[];[]].
  Proof.
    split;[apply reductions;[exact (proj1 after_start)|]|];vm_compute;reflexivity.
  Qed.
  Theorem aborted:verified BootCases.trap 420321 [(start,fault)] 1%nat false /\
    exit start fault=[AI_trap].
  Proof.
    split;[apply reductions;[exact (proj1 no_exports)|]|];vm_compute;reflexivity.
  Qed.
End BenchAdd.
