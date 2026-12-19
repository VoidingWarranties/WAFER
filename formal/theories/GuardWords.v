(* SPDX-License-Identifier: Apache-2.0 *)
(* Each little-endian cut word has a fixed rail assignment. Arithmetic
   in the firewall is 33 bits so 2^32 is an admissible exclusive end. *)
From Sable Require Export GuardMode.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Words BitNet.
Module GuardWords.
  Local Open Scope N_scope.
  Definition serializer f:=
    GuardPort.R (N.to_nat (num GuardLogic.beat f)) (N.to_nat (num GuardLogic.idx f)) (num GuardLogic.header f)
      (val GuardLogic.fetching f) (num GuardLogic.addr f) (num GuardLogic.partial f) (num GuardLogic.response f).
  Definition reply f:=GuardPort.Pins (val GuardLogic.req_ready f) (val GuardLogic.req_fault f) (num GuardLogic.resp_data f).
  Definition state f:=GuardMode.Bank (num GuardLogic.mode f) (val GuardLogic.done_q f) (num GuardLogic.status f) (serializer f).
  Definition input f:=GuardMode.Pins (val GuardLogic.cold_n f) (val GuardLogic.sealed f) (val GuardLogic.prepared f)
    (val GuardLogic.prepare_ok f) (val GuardLogic.has_start f) (val GuardLogic.launch f) (num GuardLogic.tx f) (num GuardLogic.flags f) (reply f).
  Lemma bounded n k f : num (pin n k) f<modulus n.
  Proof. apply Bits.to_N_bounded. Qed.
  Lemma size f : num GuardLogic.len f=N.of_nat (Peripheral.bytes (num GuardLogic.header f)).
  Proof.
    unfold Peripheral.bytes. rewrite Nat2N.inj_succ,N2Nat.id.
    change (clip 4 (field 4 3 (num GuardLogic.header f)+1)=N.succ (field 4 3 (num GuardLogic.header f))).
    unfold field,clip. change (modulus 4) with 16. change (modulus 3) with 8.
    set (x:=num GuardLogic.header f/16). pose proof (N.mod_lt x 8 ltac:(discriminate)).
    rewrite (N.mod_small (_+1) 16) by lia. lia.
  Qed.
  Lemma high f : num GuardLogic.top f=
    num GuardLogic.addr f+N.of_nat (Peripheral.bytes (num GuardLogic.header f)).
  Proof.
    change (clip 33 (num GuardLogic.addr f+num GuardLogic.len f)=num GuardLogic.addr f+N.of_nat (Peripheral.bytes (num GuardLogic.header f))).
    rewrite size. apply N.mod_small.
    pose proof (proj1 (GuardShift.length_ok (num GuardLogic.header f))) as B.
    pose proof (bounded 32 105 f) as A. change (num GuardLogic.addr f<4294967296) in A.
    change (modulus 33) with 8589934592. lia.
  Qed.
  Theorem permission f : val GuardLogic.permit f=GuardPort.allowed (val GuardLogic.boot_bank f) (serializer f).
  Proof.
    cbn [GuardLogic.permit GuardLogic.wide GuardLogic.size_ok GuardLogic.clear GuardLogic.no_wrap chooseb is equal leq less lit conjb disjb inv
      constant val num].
    rewrite high,size. unfold GuardPort.allowed,GuardPort.query,GuardPort.writing,Protection.allowed,Protection.width_ok,
      Protection.clear_bytes,Protection.range.
    cbn [serializer GuardPort.header GuardPort.fetching GuardPort.addr Peripheral.address Peripheral.region Peripheral.size].
    change (clip 4 (num GuardLogic.header f)) with (num GuardLogic.tag f).
    change (PhysicalState.bit 7 (num GuardLogic.header f)) with (val GuardLogic.writing f).
    set (tag:=num GuardLogic.tag f).
    assert (A:tag<16).
    { apply N.mod_lt. discriminate. }
    destruct tag as [|[[[u|u|]|[u|u|]|]|[[u|u|]|[u|u|]|]|]];try reflexivity.
    all: destruct u;try reflexivity;exfalso;lia.
  Qed.
  Lemma assemble f : num GuardLogic.assembled f=GuardPort.value (serializer f) (num GuardLogic.tx f).
  Proof.
    change (N.lor (num GuardLogic.partial f) (num GuardLogic.inserted f)=
      N.lor (num GuardLogic.partial f) (N.shiftl (num GuardLogic.tx f) (8*N.of_nat (N.to_nat (num GuardLogic.idx f))))).
    rewrite N2Nat.id. f_equal. cbn [GuardLogic.inserted mux is equal val num].
    pose proof (bounded 3 144 f) as I. change (num GuardLogic.idx f<8) in I.
    destruct (num GuardLogic.idx f) as [|[[[u|u|]|[u|u|]|]|[[u|u|]|[u|u|]|]|]];
      try reflexivity;try (exfalso;lia). now rewrite N.mul_0_r,N.shiftl_0_r.
  Qed.
  Lemma shift f : num GuardLogic.shifted f=GuardShift.shift (num GuardLogic.addr f) (num GuardLogic.tx f).
  Proof.
    change (num GuardLogic.tx f*modulus 24+field 8 24 (num GuardLogic.addr f)=
      num GuardLogic.addr f/256+num GuardLogic.tx f*2^24).
    unfold field,clip. rewrite N.mod_small;[apply N.add_comm|].
    apply N.Div0.div_lt_upper_bound. exact (bounded 32 105 f).
  Qed.
  Lemma eq x y : (x=?y)=Nat.eqb (N.to_nat x) (N.to_nat y).
  Proof. destruct (N.eqb_spec x y),(Nat.eqb_spec (N.to_nat x) (N.to_nat y));auto;lia. Qed.
  Lemma head f : val GuardLogic.head f=GuardPort.head (serializer f).
  Proof. exact (eq (num GuardLogic.beat f) 0). Qed.
  Lemma payload f : val GuardLogic.payload f=GuardPort.payload (serializer f).
  Proof. exact (eq (num GuardLogic.beat f) 5). Qed.
  Lemma final f : val GuardLogic.final f=GuardPort.final (serializer f).
  Proof. exact (eq (num GuardLogic.idx f) (num GuardLogic.last f)). Qed.
  Lemma first f : val GuardLogic.first f=GuardPort.first (serializer f).
  Proof. exact (eq (num GuardLogic.idx f) 0). Qed.
  Lemma sending f : val GuardLogic.sending f=GuardPort.sending (serializer f).
  Proof. cbn [GuardLogic.sending conjb val]. rewrite payload. reflexivity. Qed.
  Lemma transfer f : val GuardLogic.transfer f=GuardPort.transfer (serializer f).
  Proof. cbn [GuardLogic.transfer conjb chooseb val]. rewrite payload,final,first. reflexivity. Qed.
  Lemma format f : val GuardLogic.format f=GuardPort.format (serializer f) (num GuardLogic.tx f) (num GuardLogic.flags f).
  Proof. cbn [GuardLogic.format conjb same val]. rewrite head,sending. reflexivity. Qed.
  Lemma misplaced f :
    val GuardLogic.misplaced f=GuardPort.interrupted (serializer f) (num GuardLogic.tx f) (num GuardLogic.flags f).
  Proof. cbn [GuardLogic.misplaced disjb conjb inv val]. rewrite head. reflexivity. Qed.
  Lemma bad f :
    val GuardLogic.bad f=GuardPort.bad (val GuardLogic.boot_bank f) (serializer f) (num GuardLogic.tx f) (num GuardLogic.flags f).
  Proof. cbn [GuardLogic.bad disjb conjb inv val]. rewrite format,transfer,permission. reflexivity. Qed.
  Section Signals.
    Variable f:frame.
    Local Notation b:=(state f).
    Local Notation p:=(input f).
    Local Notation s:=(serializer f).
    Local Notation boot:=(GuardMode.boot b p).
    Local Notation on:=(GuardMode.active b p).
    Local Notation tx:=(num GuardLogic.tx f).
    Local Notation flags:=(num GuardLogic.flags f).
    Local Notation backend:=(reply f).
    Theorem issues:val GuardLogic.request f=GuardMode.issue b p.
    Proof. cbn [GuardLogic.request conjb inv val]. rewrite bad,transfer. reflexivity. Qed.
    Lemma ack:val GuardLogic.ack f=GuardPort.ack on boot s tx flags backend.
    Proof. cbn [GuardLogic.ack disjb conjb inv val]. rewrite issues. reflexivity. Qed.
    Lemma error:val GuardLogic.error f=GuardPort.error on boot s tx flags backend.
    Proof. cbn [GuardLogic.error disjb conjb val]. rewrite ack,bad,issues. reflexivity. Qed.
    Lemma buffer:num GuardLogic.buffer f=GuardPort.buffer s backend.
    Proof. cbn [GuardLogic.buffer mux num]. rewrite first. reflexivity. Qed.
    Theorem output:num GuardLogic.rx f=GuardMode.receive b p.
    Proof. cbn [GuardLogic.rx mux conjb inv keep num val]. rewrite ack,error,sending,buffer. reflexivity. Qed.
    Theorem handshake:num GuardLogic.handshake f=GuardMode.handshake b p.
    Proof.
      cbn [GuardLogic.handshake cat logic num]. rewrite error,ack.
      change (flag (GuardPort.error on boot s tx flags backend)*2+flag (GuardPort.ack on boot s tx flags backend)=
        GuardPort.control on boot s tx flags backend).
      unfold GuardPort.control,GuardPort.error. destruct (GuardPort.ack on boot s tx flags backend);[|reflexivity].
      match goal with |-context [true&&?v]=>destruct v;reflexivity end.
    Qed.
    Theorem data:num GuardLogic.req_data f=GuardPort.data s tx.
    Proof. cbn [GuardLogic.req_data mux num]. rewrite assemble. reflexivity. Qed.
    Theorem drain : num (part 8 56 GuardLogic.buffer) f=GuardPort.buffer s backend/256.
    Proof.
      cbn [part num]. rewrite buffer. unfold field,clip. apply N.mod_small.
      apply N.Div0.div_lt_upper_bound. unfold GuardPort.buffer.
      destruct (GuardPort.first s);[exact (bounded 64 23 f)|].
      change (num GuardLogic.response f<18446744073709551616).
      pose proof (bounded 56 211 f) as H.
      change (num GuardLogic.response f<72057594037927936) in H. lia.
    Qed.
  End Signals.
End GuardWords.
