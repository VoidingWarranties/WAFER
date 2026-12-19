(* SPDX-License-Identifier: Apache-2.0 *)
(* A prefix of any legal store is buffered only. The unique mode change
   and the write event both occur at the last accepted payload byte. *)
From Sable Require Export Octets.
From Coq Require Import List NArith Lia Bool.
Import ListNotations Processor Mirror Words PhysicalState Peripheral Packet Octets.
Module WritePacket.
  Local Open Scope N_scope.
  Definition frame (s:file) k d := BusStep.stage s (number Payload) 0 d k.
  Definition advance (s:file) k d := BusStep.stage s
    (if k =? field 4 3 (s Header) then s Resume else number Payload)
    0 (d/256) (clip 3 (k+1)).
  Definition width (s:file) := bytes (s Header).
  Definition sent (s:file) := s Data mod radix (width s).
  Definition finish (s:file) :=
    BusStep.stage s (s Resume) 0 (s Data / radix (width s)) (clip 3 (N.of_nat (width s))).
  Lemma snoc n d :
    Wire.le (S n) d = Wire.le n d ++ [d/radix n mod 256].
  Proof.
    revert d. induction n as [|n IH];intro d.
    - rewrite Packet.le_cons. change (radix 0) with 1. now rewrite N.div_1_r.
    - rewrite (Packet.le_cons (S n) d),(Packet.le_cons n d). cbn [app]. f_equal.
      rewrite (radix_S n),<-N.Div0.div_div.
      apply IH.
  Qed.
  Section Port.
    Context {M:Type} (io:port M) (s:file) (K:formed s)
      (W:bit 7 (s Header)=true) (m:M).
    Local Opaque observe BusStep.accept.
    Lemma active k d : PhysicalState.active (frame s k d).
    Proof. split;[apply BusStep.normal;exact (norm _ K)|reflexivity]. Qed.
    Lemma outgoing k d p :
      respond io m (Receiving (cmd s) p) (observe (frame s k d)) =
      put_byte io m (cmd s) p (d mod 256).
    Proof.
      rewrite (BusStep.data_pins _ eq_refl). change (frame s k d Header) with (s Header).
      rewrite W. unfold respond. change (frame s k d Data) with d.
      now rewrite Packet.low.
    Qed.
    Lemma data k d : d<2^64 ->
      BusStep.accept (frame s k d) 0 = advance s k d.
    Proof.
      intro B. rewrite BusStep.payload;[|exact (proj1 (active k d))|reflexivity|exact B|lia].
      unfold BusStep.destination,BusStep.moved,advance,frame. rewrite BusStep.nested.
      change (BusStep.stage s (number Payload) 0 d k Header) with (s Header).
      now rewrite W.
    Qed.

    Definition last := field 4 3 (s Header).
    Definition before n := frame s (N.of_nat n) (s Data / radix n).
    Definition buffer n := Receiving (cmd s) (Wire.le n (s Data)).
    Lemma limit : last < 8.
    Proof. exact (Addresses.bound 3 (s Header/modulus 4)). Qed.
    Lemma bounded n : s Data / radix n < 2^64.
    Proof.
      pose proof (value _ K) as D. pose proof (pos n) as P.
      apply N.Div0.div_lt_upper_bound. nia.
    Qed.
    Lemma partial n : N.of_nat n < last ->
      Path.moves io m (buffer n) (before n) 1 [] m (buffer (S n)) (before (S n)).
    Proof.
      intro L. pose proof limit as F. apply (Path.ready 0).
      - apply active.
      - unfold before,buffer. rewrite outgoing. unfold put_byte.
        rewrite <-snoc,Transactions.le_length.
        assert (A:(S n < size (cmd s))%nat).
        { change (S n<S (N.to_nat last))%nat. lia. }
        now rewrite (proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ A)).
      - unfold before. rewrite data by apply bounded. unfold advance.
        fold last. rewrite (proj2 (N.eqb_neq _ _) (N.lt_neq _ _ L)).
        rewrite N.Div0.div_div,radix_S,(N.mul_comm 256),Nat2N.inj_succ,N.add_1_r.
        assert (U:clip 3 (N.succ (N.of_nat n))=N.succ (N.of_nat n)).
        { apply N.mod_small. change (modulus 3) with 8. lia. }
        now rewrite U.
    Qed.
    Lemma unchanged n : N.of_nat n <= last ->
      Path.moves io m (next s) (start s) n [] m (buffer n) (before n).
    Proof.
      induction n as [|n IH];intro L.
      - unfold next,before. rewrite W. change (radix 0) with 1. rewrite N.div_1_r. exact Path.empty.
      - rewrite Nat2N.inj_succ in L.
        replace (S n) with (n+1)%nat by lia.
        pose proof (Path.compose (IH ltac:(lia)) (partial n ltac:(lia))) as P.
        now rewrite Nat.add_1_r in *.
    Qed.
    Definition j:=N.to_nat last.
    Lemma prefix :
      Path.moves io m Idle s (5+j) [] m (buffer j) (before j).
    Proof.
      apply (Path.compose (open_packet io m s K)). apply unchanged.
      unfold j. now rewrite N2Nat.id.
    Qed.
    Lemma commit :
      respond io m (buffer j) (observe (before j)) =
      match write io m (cmd s) (sent s) with
      | Some m' => Some (Drive 0 1 Idle m' [Write (cmd s) (sent s)])
      | None => failed m (cmd s)
      end.
    Proof.
      unfold before,buffer. rewrite outgoing. unfold put_byte. rewrite <-snoc.
      rewrite Transactions.le_length. change (size (cmd s)) with (S j).
      now rewrite Nat.eqb_refl,send.
    Qed.

    Lemma final :
      BusStep.accept (before j) 0 = finish s.
    Proof.
      unfold before. rewrite data by apply bounded. unfold advance,finish.
      change (width s) with (S j). fold last.
      assert (E:N.of_nat j=last) by (unfold j;apply N2Nat.id).
      now rewrite N.Div0.div_div,radix_S,(N.mul_comm 256),Nat2N.inj_succ,N.add_1_r,E,N.eqb_refl.
    Qed.
    Theorem success m' :
      write io m (cmd s) (sent s)=Some m' ->
      Path.moves io m Idle s (5+width s) [Write (cmd s) (sent s)] m' Idle (finish s).
    Proof.
      intro OK. pose proof commit as C. rewrite OK in C.
      replace (5+width s)%nat with ((5+j)+1)%nat by (change (width s) with (S j);lia).
      exact (Path.compose prefix (Path.ready 0 (active _ _) C final)).
    Qed.
    Theorem rejected :
      write io m (cmd s) (sent s)=None ->
      exists t, Path.moves io m Idle s (5+width s) [Failed (cmd s)] m Idle t /\
                t State=number Halt /\ t Status=10.
    Proof.
      intro D. pose proof commit as C. rewrite D in C.
      destruct (Path.device_fault io m (buffer j) (before j) 0 m (cmd s) (active _ _) C)
        as [t [T F]]. exists t. split;[|exact F].
      replace (5+width s)%nat with ((5+j)+1)%nat by (change (width s) with (S j);lia).
      exact (Path.compose prefix T).
    Qed.
  End Port.
End WritePacket.
