(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Bool NArith ZArith.
From Sable Require Import Miter Slice Gates Ripple Wire PilotFiles WasmPilot.
Import ListNotations.

Module Pilot.
  Theorem slice_preserves : Ripple.preserves Gates.mapped.
  Proof.
    unfold Ripple.preserves. intros a b c.
    rewrite Gates.refines_rule, Slice.truth_table.
    destruct a,b,c; reflexivity.
  Qed.

  Definition i32_add (x y : N) :=
    (Ripple.chain Gates.mapped 32 x y false mod 2^32)%N.
  Lemma arbitrary_i32 x y :
    (x < 2^32)%N -> (y < 2^32)%N -> i32_add x y = ((x+y) mod 2^32)%N.
  Proof.
    intros X Y. unfold i32_add.
    rewrite (Ripple.sum _ slice_preserves 32 x y false X Y).
    now rewrite N.add_0_r.
  Qed.

  Definition answer := i32_add 40 2.
  Theorem result : answer = 42%N.
  Proof. unfold answer. rewrite arbitrary_i32; reflexivity. Qed.

  (* The abstraction boundary is a write of the function result to slot 0.
     It does not identify the whole CPU with a chain of adder slices. *)
  Theorem pilot rs :
    13 <= Wire.capacity rs ->
    wasm_file = WasmPilot.encoding /\ WasmPilot.initialized /\
    Gates.denotes mapped_file Gates.mapped /\
    WasmPilot.runs (Z.of_N answer) /\
    Wire.run rs (Wire.value_write 0 answer) =
      ([242;0;0;0;0;42;0;0;0;0;0;0;0]%N, []).
  Proof.
    intro Enough. split; [exact WasmPilot.exact_bytes|].
    split; [exact WasmPilot.prepare|].
    split; [exact Gates.bound|].
    rewrite result. split; [exact WasmPilot.invoke |].
    apply Wire.write_complete. exact Enough.
  Qed.

  (* Invert only the observed low sum bit. The remaining stages see the
     same carry. A concrete 40 + 2 transaction must expose 43. *)
  Definition faulty :=
    let '(s,k) := Gates.cells true false false false in
    ((N.b2n s + 2 * Ripple.chain Gates.mapped 31 20 1 k) mod 2^32)%N.
  Theorem counterexample :
    Gates.denotes mutant_file (Gates.cells true) /\
    Miter.check (Miter.differs (Gates.cells true) Slice.actual) = false /\
    faulty = 43%N /\ Wire.value_write 0 faulty <> Wire.value_write 0 answer.
  Proof.
    destruct Gates.negative_control as [bound [rejected _]].
    split; [exact bound|]. split; [exact rejected|].
    rewrite result. split; vm_compute; reflexivity || discriminate.
  Qed.
End Pilot.
