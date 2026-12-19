(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export LoadWord.
From Coq Require Import List NArith Lia Bool.
Import ListNotations Words Mirror Payload.
Module MemoryPort.
  Local Open Scope N_scope.
  Definition target (k:eqtype.Equality.sort i32) := Wasm_int.N_of_uint i32m k.
  Record active (s:file) (p:pins) (snap:Snapshot.store)
                (k:eqtype.Equality.sort i32) (off op:N) : Prop := {
    normal : Cycle.normal s;
    high : p RstN = 1;
    state : s State = number Access;
    operation : s Op = op;
    pointer : Addresses.base s = target k;
    offset : s Aux = off;
    pages : s Pages = Snapshot.pages snap;
    fits : off < 2^32
  }.
  Definition command a n := Peripheral.Command 4 a n false.
  Definition request (s:file) (p:pins) wr a n :=
    let next:=Clock.next s p in
    next State = number Head /\ next Address = a /\
    next Header = flag wr*128 + (N.of_nat n-1)*16 + 4 /\
    next Resume = (if wr then number Fetch else number Load) /\
    (wr = true -> next Data = s Y).
  Definition trapped (s:file) (p:pins) :=
    Clock.next s p State = number Halt /\ Clock.next s p Status = 5 /\
    Clock.next s p Address = s Address /\ Clock.next s p Data = s Data.
  Definition width_ok op n := N.of_nat n = Addresses.last op + 1.
  Lemma check s p snap k off op n :
    active s p snap k off op -> width_ok op n -> Snapshot.pages snap <= 65536 ->
    let a:=target k+off in
    let bound:=Snapshot.pages snap*65536 in
    (a + N.of_nat n <= bound -> request s p (negb (op <? 54)) a n) /\
    (bound < a + N.of_nat n -> trapped s p).
  Proof.
    intros [N H S O B A P F] W C a limit.
    assert (E:Addresses.end_byte s+1 = a+N.of_nat n).
    { unfold Addresses.end_byte,a. unfold width_ok in W. rewrite O,A,B,W. lia. }
    split.
    - intro R. pose proof (Addresses.authorized _ _ N H S ltac:(lia) ltac:(lia) ltac:(unfold limit in R;lia)) as T.
      unfold request,a. cbv zeta in T. rewrite O,A,B in T.
      assert (M:N.of_nat n-1=Addresses.last op) by (unfold width_ok in W;lia).
      rewrite M. exact T.
    - intro R. unfold trapped,limit in *. apply Addresses.rejected; auto;lia.
  Qed.
  Lemma width_load l : width_ok (opcode l) (bytes l) /\ negb (opcode l <? 54) = false.
  Proof. cases l;split;reflexivity. Qed.
  Inductive writing :=
    | W32 | W64 | WF32 | WF64 | W32Byte | W32Half | W64Byte | W64Half | W64Word.
  Definition code op :=
    match op with
    | W32 => 54 | W64 => 55 | WF32 => 56 | WF64 => 57
    | W32Byte => 58 | W32Half => 59 | W64Byte => 60 | W64Half => 61 | W64Word => 62
    end.
  Definition kind op :=
    match op with
    | W32 | W32Byte | W32Half => T_i32
    | WF32 => T_f32 | WF64 => T_f64 | _ => T_i64
    end.
  Definition pack op :=
    match op with
    | W32Byte | W64Byte => Some Tp_i8
    | W32Half | W64Half => Some Tp_i16
    | W64Word => Some Tp_i32
    | _ => None
    end.
  Definition count op :=
    match pack op with Some tp => tp_length tp | None => t_length (kind op) end.
  Lemma width_store op :
    width_ok (code op) (count op) /\ negb (code op <? 54) = true /\
    (count op <= t_length (kind op))%nat.
  Proof. destruct op;repeat split;try reflexivity;vm_compute;lia. Qed.
End MemoryPort.
