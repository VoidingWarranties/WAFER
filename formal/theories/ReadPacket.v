(* SPDX-License-Identifier: Apache-2.0 *)
(* One read obtains a single snapshot at the first data byte. The
   core then uses the same shifter for payload and zero padding. *)
From Sable Require Export Octets.
From Coq Require Import List NArith Lia Bool.
Import ListNotations Processor Mirror Words PhysicalState Peripheral Packet Octets.
Module ReadPacket.
  Local Open Scope N_scope.
  Definition finish s v := BusStep.stage s (s Resume) 0 v 0.
  Definition phase (s:file) k :=
    if k =? 8 then s Resume else if k <=? field 4 3 (s Header)
    then number Payload else number Pad.
  Definition frame (s:file) k d :=
    BusStep.stage s (phase s k) 0 d (clip 3 k).
  Lemma small k : k < 8 -> clip 3 k = k.
  Proof. intro K. now apply N.mod_small. Qed.
  Section Port.
    Context {M:Type} (io:port M) (s:file) (K:formed s)
      (R:bit 7 (s Header)=false).
    Local Opaque observe BusStep.accept tick.
    Lemma fits : field 4 3 (s Header) < 8.
    Proof. exact (Addresses.bound 3 (s Header/modulus 4)). Qed.
    Lemma alignment (m:M) k d :
      field 4 3 (s Header) < k -> k<8 -> d<2^64 ->
      Path.moves io m Idle (frame s k d) 1 [] m Idle (frame s (k+1) (shifted d 0)).
    Proof.
      intros L B D. assert (P:frame s k d State=number Pad).
      { change (phase s k=number Pad). unfold phase.
        rewrite (proj2 (N.eqb_neq k 8) ltac:(lia)),(proj2 (N.leb_gt _ _) L). reflexivity. }
      apply Path.internal;[rewrite P;reflexivity|rewrite P;discriminate|].
      rewrite BusStep.align;[|apply BusStep.normal;exact (norm _ K)|exact P|exact D].
      unfold frame. rewrite BusStep.nested.
      change (BusStep.stage s (phase s k) 0 d (clip 3 k) Step) with (clip 3 k).
      rewrite (small k B). unfold phase.
      destruct (k =? 7) eqn:E;[apply N.eqb_eq in E;subst k;reflexivity|].
      apply N.eqb_neq in E.
      rewrite (proj2 (N.eqb_neq (k+1) 8) ltac:(lia)),
              (proj2 (N.leb_gt (k+1) (field 4 3 (s Header))) ltac:(lia)).
      reflexivity.
    Qed.

    Lemma payload k d :
      k <= field 4 3 (s Header) ->
      frame s k d State = number Payload.
    Proof.
      intro L. pose proof fits as B. change (phase s k = number Payload). unfold phase.
      now rewrite (proj2 (N.eqb_neq k 8) ltac:(lia)),(proj2 (N.leb_le _ _) L).
    Qed.
    Lemma data k d b : k <= field 4 3 (s Header) -> d<2^64 -> b<256 ->
      BusStep.accept (frame s k d) b = frame s (k+1) (shifted d b).
    Proof.
      intros L D B. pose proof fits as F.
      rewrite BusStep.payload;[|apply BusStep.normal;exact (norm _ K)|now apply payload|exact D|exact B].
      unfold frame. rewrite BusStep.nested. unfold BusStep.destination,BusStep.moved.
      change (BusStep.stage s (phase s k) 0 d (clip 3 k) Step) with (clip 3 k).
      change (BusStep.stage s (phase s k) 0 d (clip 3 k) Header) with (s Header).
      change (BusStep.stage s (phase s k) 0 d (clip 3 k) Resume) with (s Resume).
      rewrite (small k ltac:(lia)),R.
      assert (E:(if k =? field 4 3 (s Header) then
              if false || (k =? 7) then s Resume else number Pad
              else number Payload) = phase s (k+1)).
      { unfold phase. destruct (k =? field 4 3 (s Header)) eqn:E,
          (k =? 7) eqn:G,(k+1 =? 8) eqn:H,(k+1 <=? field 4 3 (s Header)) eqn:J;
        try reflexivity;rewrite ?N.eqb_eq,?N.eqb_neq,?N.leb_le,?N.leb_gt in *;lia. }
      now rewrite E.
    Qed.
    Lemma fill (m:M) n k d :
      field 4 3 (s Header)<k -> k+N.of_nat n=8 -> d<2^64 ->
      Path.moves io m Idle (frame s k d) n [] m Idle
        (finish s (feed d (repeat 0 n))).
    Proof.
      revert k d. induction n as [|n IH];intros k d L N D.
      - change (k+0=8) in N. rewrite N.add_0_r in N. subst k. exact Path.empty.
      - rewrite Nat2N.inj_succ in N. exact
          (Path.compose (alignment m k d L ltac:(lia) D)
            (IH (k+1) (shifted d 0) ltac:(lia) ltac:(lia) (bound _ 0 D ltac:(lia)))).
    Qed.

    Lemma accept m l m' l' es k d b :
      k <= field 4 3 (s Header) -> d<2^64 -> b<256 ->
      respond io m l (0,20,252) = Some (Drive b 1 l' m' es) ->
      Path.moves io m l (frame s k d) 1 es m' l' (frame s (k+1) (shifted d b)).
    Proof.
      intros L D B P. apply (Path.ready b).
      - split;[apply BusStep.normal;exact (norm _ K)|now rewrite (payload _ _ L)].
      - rewrite (BusStep.data_pins _ (payload _ _ L)).
        change (frame s k d Header) with (s Header). now rewrite R.
      - now apply data.
    Qed.
    Lemma tail m n pad k d v :
      k+N.of_nat n = field 4 3 (s Header)+1 ->
      k+N.of_nat (n+pad)=8 -> d<2^64 ->
      Path.moves io m (drain (Wire.le n v)) (frame s k d) (n+pad) [] m Idle
        (finish s (feed d (Wire.le n v++repeat 0 pad))).
    Proof.
      revert k d v. induction n as [|n IH];intros k d v L N D.
      - change (k+0=field 4 3 (s Header)+1) in L.
        exact (fill m pad k d ltac:(lia) N D).
      - rewrite Nat2N.inj_succ in L. cbn [Nat.add] in N. rewrite Nat2N.inj_succ in N.
        rewrite Packet.le_cons. exact
          (Path.compose
            (accept m (Sending (v mod 256::Wire.le n (v/256))) m (drain (Wire.le n (v/256)))
              [] k d (v mod 256) ltac:(lia) D (low v) eq_refl)
            (IH (k+1) (shifted d (v mod 256)) (v/256) ltac:(lia) ltac:(lia)
              (bound _ _ D (low v)))).
    Qed.
    Definition following := N.to_nat (field 4 3 (s Header)).
    Lemma resumed m m' v :
      read io m (cmd s)=Some (m',v) ->
      v<radix (bytes (s Header)) ->
      Path.moves io m (next s) (start s) 8 [Read (cmd s) v] m' Idle (finish s v).
    Proof.
      intros OK V. pose proof fits as F.
      set (n:=following). set (pad:=(8-S n)%nat).
      assert (A:N.of_nat n=field 4 3 (s Header)) by (unfold n,following;apply N2Nat.id).
      assert (L:(S n<=8)%nat) by lia. assert (N:1+N.of_nat (n+pad)=8) by (unfold pad;lia).
      pose proof (value _ K) as D.
      assert (P:respond io m (next s) (0,20,252)=
         Some (Drive (v mod 256) 1 (drain (Wire.le n (v/256))) m' [Read (cmd s) v])).
      { unfold next. rewrite R. change (respond io m (First (cmd s)) (0,20,252)) with (begin_read io m (cmd s)).
        unfold begin_read. rewrite OK. change (size (cmd s)) with (S n). now rewrite Packet.le_cons. }
      pose proof (Path.compose
        (accept m (next s) m' (drain (Wire.le n (v/256))) [Read (cmd s) v]
            0 (s Data) (v mod 256) (N.le_0_l _) D (low v) P)
        (tail m' n pad 1 (shifted (s Data) (v mod 256)) (v/256)
            ltac:(lia) N (bound _ _ D (low v)))) as T.
      assert (E:feed (shifted (s Data) (v mod 256)) (Wire.le n (v/256)++repeat 0 pad) = v).
      { change (feed (s Data) ((v mod 256::Wire.le n (v/256))++repeat 0 pad)=v).
        rewrite <-Packet.le_cons,cat,zeros. now apply receive. }
      rewrite E in T. replace (1+(n+pad))%nat with 8%nat in T by lia.
      assert (Z:frame s 0 (s Data)=start s).
      { unfold frame,phase. rewrite (proj2 (N.leb_le _ _) (N.le_0_l _)). reflexivity. }
      rewrite Z in T.
      exact T.
    Qed.

    Theorem success m m' v :
      read io m (cmd s)=Some (m',v) -> v<radix (bytes (s Header)) ->
      Path.moves io m Idle s 13 [Read (cmd s) v] m' Idle (finish s v).
    Proof.
      intros OK V. exact (Path.compose (open_packet io m s K) (resumed _ _ _ OK V)).
    Qed.
    Theorem rejected m : read io m (cmd s)=None ->
      exists t, Path.moves io m Idle s 6 [Failed (cmd s)] m Idle t /\
                t State=number Halt /\ t Status=10.
    Proof.
      intro D. assert (A:active (start s)).
      { split;[apply BusStep.normal;exact (norm _ K)|reflexivity]. }
      assert (P:respond io m (next s) (observe (start s)) = failed m (cmd s)).
      { rewrite (BusStep.data_pins _ eq_refl). unfold next.
        change (start s Header) with (s Header). rewrite R.
        change (begin_read io m (cmd s)=failed m (cmd s)).
        unfold begin_read. now rewrite D. }
      destruct (Path.device_fault io m (next s) (start s) 0 m (cmd s) A P) as [t [T F]].
      exists t. split;[exact (Path.compose (open_packet io m s K) T)|exact F].
    Qed.
  End Port.
End ReadPacket.
