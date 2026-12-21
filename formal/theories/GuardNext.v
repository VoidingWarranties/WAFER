(* SPDX-License-Identifier: Apache-2.0 *)
(* The 128-row phase table and all D and output equations are included.
   The encoded transition also defines wraparound on unused power-up states. *)
From WAFER Require Export GuardWords.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Words BitNet.
Module GuardNext.
  Local Open Scope N_scope.
  Lemma rom n : clip 4 (GuardBits.select n)=GuardBits.select n.
  Proof.
    apply N.mod_small. unfold GuardBits.select. change 15 with (N.ones 4).
    rewrite N.land_ones. apply N.mod_lt. discriminate.
  Qed.
  Theorem lookup n index f :
    (n<128)%nat -> num index f<=N.of_nat n ->
    num (GuardLogic.lookup index n) f=GuardBits.select (N.to_nat (num index f)).
  Proof.
    induction n as [|n IH];intros A B.
    - cbn [GuardLogic.lookup num lit]. rewrite rom.
      replace (N.to_nat (num index f)) with O by lia. reflexivity.
    - change ((if num index f=?clip 7 (N.of_nat (S n))
               then clip 4 (GuardBits.select (S n)) else num (GuardLogic.lookup index n) f)=
        GuardBits.select (N.to_nat (num index f))).
      assert (E:clip 7 (N.of_nat (S n))=N.of_nat (S n)).
      { apply N.mod_small. change (modulus 7) with 128. lia. }
      rewrite E,rom. destruct (N.eqb_spec (num index f) (N.of_nat (S n))) as [->|U].
      + now rewrite Nat2N.id.
      + apply IH;lia.
  Qed.
  Lemma arg_bound e : GuardMode.arg e<8.
  Proof. destruct e;reflexivity. Qed.
  Section Signals.
    Variable f:frame.
    Local Notation b:=(GuardWords.state f).
    Local Notation p:=(GuardWords.input f).
    Local Notation s:=(GuardWords.serializer f).
    Local Notation boot:=(GuardMode.boot b p).
    Local Notation on:=(GuardMode.active b p).
    Local Notation tx:=(num GuardLogic.tx f).
    Local Notation flags:=(num GuardLogic.flags f).
    Local Notation reply:=(GuardWords.reply f).
    Lemma interrupted:val GuardLogic.interrupted f=GuardMode.interrupt b p.
    Proof. cbn [GuardLogic.interrupted conjb val]. rewrite GuardWords.misplaced. reflexivity. Qed.
    Lemma action : num GuardLogic.action f=GuardMode.arg (GuardMode.action b p).
    Proof.
      cbn [GuardLogic.action mux num disjb conjb val]. rewrite interrupted.
      unfold GuardMode.action.
      assert (E:forall (t:bool) a c,GuardMode.arg (if t then a else c)=
        (if t then GuardMode.arg a else GuardMode.arg c)) by (intros [];reflexivity).
      now rewrite !E.
    Qed.
    Lemma following :
      num GuardLogic.following f=GuardBits.select (8*N.to_nat (GuardMode.mode b)+Handoff.arg (GuardMode.action b p)).
    Proof.
      unfold GuardLogic.following. rewrite lookup by
       (first [lia|cbn [cat num];rewrite action;pose proof (arg_bound (GuardMode.action b p));
        pose proof (GuardWords.bounded 4 137 f) as H0;change (num GuardLogic.mode f<16) in H0;
        change (modulus 3) with 8;lia]).
      cbn [cat num]. rewrite action. f_equal. change (GuardMode.mode b) with (num GuardLogic.mode f).
      change (modulus 3) with 8. unfold GuardMode.arg. lia.
    Qed.
    Lemma mode:num GuardLogic.mode_d f=GuardMode.phase b p.
    Proof. cbn [GuardLogic.mode_d mux num]. rewrite following. reflexivity. Qed.
    Lemma done_d:val GuardLogic.done_d f=GuardMode.latched b p.
    Proof. cbn [GuardLogic.done_d conjb inv val]. rewrite interrupted. reflexivity. Qed.
    Lemma report:num GuardLogic.status_d f=GuardMode.report b p.
    Proof. cbn [GuardLogic.status_d mux num conjb val is equal]. rewrite action. reflexivity. Qed.
    Lemma clear:val GuardLogic.clear_all f=
      negb on || GuardPort.error on boot s tx flags reply || GuardPort.interrupted s tx flags || GuardPort.halted flags.
    Proof. cbn [GuardLogic.clear_all disjb val]. rewrite GuardWords.error,GuardWords.misplaced. reflexivity. Qed.
    Local Notation r:=(GuardMode.advance b p).
    Local Notation reset:=(negb on || GuardPort.error on boot s tx flags reply ||
      GuardPort.interrupted s tx flags || GuardPort.halted flags).
    Local Notation ok:=(GuardPort.ack on boot s tx flags reply).
    Local Ltac expose :=
      change (GuardMode.advance b p) with (GuardPort.next on boot s tx flags reply);
      unfold GuardPort.next,GuardPort.accept;destruct reset;[|destruct ok;[destruct (GuardPort.head s),(GuardPort.payload s)|]].
    Lemma d_header:num GuardLogic.header_d f=GuardPort.header r.
    Proof.
      cbn [GuardLogic.header_d GuardLogic.change mux num]. rewrite clear,GuardWords.ack,GuardWords.head.
      change (num GuardLogic.header f) with (GuardPort.header s).
      expose;reflexivity.
    Qed.
    Lemma d_fetch:val GuardLogic.fetching_d f=GuardPort.fetching r.
    Proof.
      cbn [GuardLogic.fetching_d chooseb conjb inv val]. rewrite clear,GuardWords.ack,GuardWords.head.
      change (val GuardLogic.fetch f) with (PhysicalState.bit 7 flags).
      expose;reflexivity.
    Qed.
    Lemma d_address:num GuardLogic.addr_d f=GuardPort.addr r.
    Proof.
      cbn [GuardLogic.addr_d GuardLogic.change mux num]. rewrite clear,GuardWords.ack,GuardWords.head,GuardWords.payload,GuardWords.shift.
      expose;reflexivity.
    Qed.
    Lemma d_partial:num GuardLogic.partial_d f=GuardPort.partial r.
    Proof.
      cbn [GuardLogic.partial_d GuardLogic.change mux num conjb val].
      rewrite clear,GuardWords.ack,GuardWords.head,GuardWords.payload,GuardWords.assemble.
      change (val GuardLogic.writing f) with (GuardPort.writing s).
      expose;try reflexivity;destruct (GuardPort.writing s);reflexivity.
    Qed.
    Lemma d_response:num GuardLogic.response_d f=GuardPort.response r.
    Proof.
      cbn [GuardLogic.response_d GuardLogic.change mux num].
      rewrite clear,GuardWords.ack,GuardWords.sending,GuardWords.drain. unfold GuardPort.sending.
      assert (D:GuardPort.head s=true -> GuardPort.payload s=false).
      { unfold GuardPort.head,GuardPort.payload. rewrite Nat.eqb_eq. intros ->. reflexivity. }
      expose;try reflexivity;try (specialize (D eq_refl);discriminate);destruct (GuardPort.writing s);reflexivity.
    Qed.
    Lemma counters (i:wire 3) k : i=pin 3 k ->
      clip 3 (N.of_nat (N.to_nat (num i f)))=num i f.
    Proof. intros ->. rewrite N2Nat.id. apply N.mod_small,GuardWords.bounded. Qed.
    Lemma increment (i:wire 3) :
      clip 3 (N.of_nat (S (N.to_nat (num i f))))=num (sum i 1) f.
    Proof.
      rewrite Nat2N.inj_succ,N2Nat.id. replace (N.succ (num i f)) with (num i f+1) by lia.
      reflexivity.
    Qed.
    Lemma d_beat:num GuardLogic.beat_d f=clip 3 (N.of_nat (GuardPort.beat r)).
    Proof.
      cbn [GuardLogic.beat_d GuardLogic.change mux num]. rewrite clear,GuardWords.ack,GuardWords.head,GuardWords.payload,GuardWords.final.
      expose;try reflexivity;try (symmetry;apply increment);
        try (symmetry;exact (counters GuardLogic.beat 141 eq_refl)).
      destruct (GuardPort.final s);[reflexivity|symmetry;exact (counters GuardLogic.beat 141 eq_refl)].
    Qed.
    Lemma d_idx:num GuardLogic.idx_d f=clip 3 (N.of_nat (GuardPort.idx r)).
    Proof.
      cbn [GuardLogic.idx_d GuardLogic.change mux num]. rewrite clear,GuardWords.ack,GuardWords.head,GuardWords.payload,GuardWords.final.
      expose;try reflexivity;try (symmetry;exact (counters GuardLogic.idx 144 eq_refl)).
      destruct (GuardPort.final s);[reflexivity|symmetry;exact (increment GuardLogic.idx)].
    Qed.
    Lemma ports : map (meaning f) GuardLogic.pins=GuardMode.ports b p.
    Proof.
      cbn [GuardLogic.pins map]. unfold meaning,one,bus. cbn [projT1 projT2 logic num].
      rewrite GuardWords.output,GuardWords.handshake,GuardWords.issues,GuardWords.data. reflexivity.
    Qed.
    Lemma digits n x : encode (n,clip n x)=encode (n,x).
    Proof.
      unfold encode. cbn [fst snd]. f_equal. apply Bits.to_N_inj.
      rewrite !Bits.to_N_of_N_mod. unfold clip,modulus. apply N.Div0.mod_mod.
    Qed.
    Lemma registers :
      flat_map encode (map (meaning f) GuardLogic.d)=flat_map encode (GuardMode.registers (GuardMode.tick b p)).
    Proof.
      cbn [GuardLogic.d map]. unfold meaning,one,bus. cbn [projT1 projT2 logic num].
      rewrite done_d,report,d_header,d_fetch,d_address,mode,d_beat,d_idx,d_partial,d_response.
      cbn [flat_map]. rewrite !digits. reflexivity.
    Qed.
    Theorem edge :
      flat_map encode (map (meaning f) GuardLogic.all)=GuardMode.edge b p.
    Proof.
      unfold GuardLogic.all,GuardMode.edge. rewrite map_app,!flat_map_app,ports,registers. reflexivity.
    Qed.
  End Signals.
End GuardNext.
