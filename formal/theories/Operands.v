(* SPDX-License-Identifier: Apache-2.0 *)
(* Typed operand suffix represented top first. Lower addresses may
   contain caller frames or other live values and must be preserved. *)
From WAFER Require Export Pop.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine.
Module Operands.
  Local Open Scope N_scope.
  Lemma raw32 i : Linear.raw (VAL_int32 i)<2^32.
  Proof.
    pose proof (Wasm_int.Int32.unsigned_range i) as L.
    change (0<=Wasm_int.Int32.unsigned i<4294967296)%Z in L.
    change (Z.to_N (Wasm_int.Int32.unsigned i)<2^32). lia.
  Qed.
  Lemma target i : Linear.raw (VAL_int32 i)=MemoryPort.target i.
  Proof. reflexivity. Qed.
  Lemma narrow i : clip 32 (Linear.raw (VAL_int32 i))=MemoryPort.target i.
  Proof. rewrite <-target. apply N.mod_small,raw32. Qed.
  Lemma raw v : Linear.raw v<2^64.
  Proof.
    destruct v as [i|i|f|f];unfold Linear.raw;cbn [Linear.unsigned].
    - pose proof (Wasm_int.Int32.unsigned_range i). change Wasm_int.Int32.modulus with 4294967296%Z in *. lia.
    - pose proof (Wasm_int.Int64.unsigned_range i). change Wasm_int.Int64.modulus with 18446744073709551616%Z in *. lia.
    - pose proof (Int.unsigned_range (Float32.to_bits f)). change Int.modulus with 4294967296%Z in *. lia.
    - pose proof (Int64.unsigned_range (Float.to_bits f)). change Int64.modulus with 18446744073709551616%Z in *. lia.
  Qed.
  Fixpoint stack snap h (vs:list value) : Prop :=
    match vs with
    | [] => True
    | v::tl => h>0 /\ Snapshot.get snap 2 (h-1)=Some (Linear.raw v) /\ stack snap (h-1) tl
    end.
  Definition intact snap snap' h :=
    forall r a, r<>4 -> (r<>2 \/ a<h) -> Snapshot.get snap' r a=Snapshot.get snap r a.
  Lemma keep snap snap' h vs :
    stack snap h vs -> intact snap snap' h -> stack snap' h vs.
  Proof.
    revert h. induction vs as [|v vs IH];intros h L P;[exact I|].
    destruct L as [G [F K]]. split;[exact G|]. split.
    - now rewrite P by lia.
    - apply IH;[exact K|]. intros r a R A. apply P;lia.
  Qed.
  Lemma transfer snap snap' snap'' h :
    intact snap snap' h -> intact snap' snap'' h -> intact snap snap'' h.
  Proof. intros L U r a D A. now rewrite (U _ _ D A),(L _ _ D A). Qed.
  Lemma put snap h v : intact snap (StackPort.added snap h v) h.
  Proof.
    intros r a D A. apply Snapshot.distinct;lia.
  Qed.
  Lemma pushed snap h v vs :
    stack snap h vs ->
    stack (StackPort.added snap h (Linear.raw v)) (h+1) (v::vs).
  Proof.
    intro A. split;[lia|]. replace (h+1-1) with h by lia.
    split;[apply Snapshot.written|exact (keep _ _ _ _ A (put _ _ _))].
  Qed.
  Lemma popped snap h v vs : stack snap h (v::vs) ->
    h>0 /\ StackPort.on_stack snap (h-1) (Linear.raw v) /\ stack snap (h-1) vs.
  Proof. intros [P [C L]]. split;[exact P|]. split;[split;[exact C|apply raw]|exact L]. Qed.
  Lemma memory snap a n v h : intact snap (Snapshot.scatter snap a n v) h.
  Proof. intros r i R A. apply Snapshot.untouched;auto. Qed.
End Operands.
