(* SPDX-License-Identifier: Apache-2.0 *)
(* One guard clock either waits for the backend or realizes exactly
   the protocol transducer. Denied operations need no backend access. *)
From Sable Require Export PacketState.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Words Peripheral PhysicalState Transactions GuardPort PacketState.
Module Serializer.
  Local Open Scope N_scope.
  Section Beat.
    Context {M:Type} (io:port M) (boot:bool) (m:M) (noise:reply_pins).
    Local Notation dev:=(Protection.limited boot io).
    Definition timely s tx f:=request true boot s tx f=true -> ready noise=true.
    Definition agrees s tx f r:=matches io boot s tx f m noise r.
    Lemma idle_beat h k a v x tx f r :
      let s:=R 0 0 h k a v x in
      tx<256 -> respond dev m Idle (tx,f,252)=Some r -> agrees s tx f r.
    Proof.
      intros s B. unfold respond. rewrite (proj2 (N.ltb_lt _ _) B). cbn [andb].
      destruct (N.eqb_spec f 0) as [->|F0].
      { destruct (N.eqb_spec tx 0) as [->|N];[|discriminate].
        intro E. injection E as <-. repeat split. apply PacketState.idle. }
      destruct (N.eqb_spec f 32) as [->|F1].
      { destruct (N.eqb_spec tx 0) as [->|N];[|discriminate].
        intro E. injection E as <-. now repeat split. }
      destruct (N.eqb_spec f 96) as [->|F2].
      { destruct (tx=?0) eqn:N;[discriminate|].
        intro E. injection E as <-. unfold agrees,matches,next. cbv zeta.
        unfold interrupted. rewrite N. now repeat split. }
      destruct ((_ || _) && _ && _) eqn:C;[|discriminate].
      unfold Peripheral.ack. intro E. injection E as <-.
      rewrite !andb_true_iff,orb_true_iff,!andb_true_iff,!N.eqb_eq in C.
      destruct C as [[[->|[-> ->]] _] _];apply quiet;try reflexivity;
        apply (PacketState.address _ _ _ []);[cbn;lia|constructor|cbn;lia|constructor].
    Qed.
    Lemma address_beat h k x bs tx f r :
      let s:=R (S (length bs)) 0 h k (GuardShift.place bs) 0 x in
      (length bs<4)%nat -> GuardShift.clean bs -> tx<256 ->
      respond dev m (Addr h k bs) (tx,f,252)=Some r -> agrees s tx f r.
    Proof.
      intros s L C B. unfold respond. rewrite (proj2 (N.ltb_lt _ _) B).
      destruct (N.eqb_spec f 4) as [->|F];[|discriminate].
      assert (P:payload s=false) by (unfold payload;apply Nat.eqb_neq;cbn [s beat];lia).
      assert (Y:format s tx 4=true).
      { unfold format,sending. rewrite P. reflexivity. }
      assert (T:transfer s=false) by (unfold transfer;now rewrite P).
      rewrite N.eqb_refl. cbn [andb]. cbv iota zeta beta. unfold Peripheral.ack. intro V.
      match type of V with (if ?t then _ else _)=_=>destruct t eqn:E end;
        [apply Nat.eqb_eq in E|apply Nat.eqb_neq in E];
        injection V as <-;apply quiet;try exact Y;try exact T;try reflexivity;
        try (unfold sending;now rewrite P);
        unfold accept;rewrite P;cbn [s beat head idx header fetching addr partial response
          Nat.eqb negb];rewrite GuardShift.shifted by assumption.
      - rewrite GuardShift.finish by assumption.
        assert (Z:length bs=3%nat) by (rewrite app_length in E;cbn [length] in E;rewrite Nat.add_1_r in E;injection E as E;exact E).
        rewrite Z. apply started.
      - assert (Z:length (bs++[tx])=S (length bs)) by (rewrite app_length;apply Nat.add_1_r).
        rewrite <-Z. apply PacketState.address;[|now apply GuardShift.add_clean].
        change (length (bs++[tx])<>4%nat) in E.
        change (length (bs++[tx])<4)%nat. rewrite Z in E |- *. lia.
    Qed.
    Lemma reading h k a x tx f r :
      let s:=R 5 0 h k a 0 x in
      bit 7 h=false -> timely s tx f ->
      respond dev m (First (cmd h k a)) (tx,f,252)=Some r -> agrees s tx f r.
    Proof.
      intros s W A. unfold respond. destruct (_ && _);[|discriminate].
      destruct ((f=?20)&&(tx=?0)) eqn:G;[|discriminate].
      rewrite andb_true_iff,!N.eqb_eq in G. destruct G as [-> ->].
      assert (J:writing s=false) by exact W.
      assert (F:format s 0 20=true) by (unfold format,sending;rewrite J;reflexivity).
      assert (T:transfer s=true) by (unfold transfer;rewrite J;reflexivity).
      unfold begin_read. destruct (read dev m (cmd h k a)) as [[u v]|] eqn:D.
      - change (size (cmd h k a)) with (bytes h).
        rewrite <-(GuardShift.first _ v (proj1 (GuardShift.length_ok h))).
        set (b:=v mod 2^64). unfold bytes. rewrite Packet.le_cons. intro E. injection E as <-.
        apply (admitted _ _ _ _ _ _ _ _ _ _ _ b);try reflexivity;try assumption.
        + unfold effect_at,commit. rewrite J. change (query s) with (cmd h k a).
          now rewrite D.
        + unfold sending. rewrite J. reflexivity.
        + unfold accept. rewrite J. pose proof (buffered h k a (b/256) 0 W (proj2 (GuardShift.length_ok h))) as L.
          cbn [bytes Nat.sub] in L. rewrite Nat.sub_0_r in L. exact L.
      - unfold Peripheral.failed. intro E. injection E as <-.
        apply blocked;try reflexivity;try assumption.
        unfold effect_at,commit. rewrite J. change (query s) with (cmd h k a).
        now rewrite D.
    Qed.
    Lemma draining i h k a x tx f r :
      let s:=R 5 i h k a 0 x in
      bit 7 h=false -> (0<i<bytes h)%nat ->
      respond dev m (Sending (Wire.le (bytes h-i) x)) (tx,f,252)=Some r -> agrees s tx f r.
    Proof.
      intros s W B.
      replace (bytes h-i)%nat with (S (bytes h-S i)) by lia.
      rewrite Packet.le_cons. unfold respond. destruct (_ && _);[|discriminate].
      destruct ((f=?20)&&(tx=?0)) eqn:G;[|discriminate].
      rewrite andb_true_iff,!N.eqb_eq in G. destruct G as [-> ->]. intro E. injection E as <-.
      assert (J:writing s=false) by exact W.
      assert (Z:first s=false) by (unfold first;apply Nat.eqb_neq;cbn [idx s];lia).
      apply quiet;try reflexivity.
      - unfold format,sending. rewrite J. reflexivity.
      - unfold transfer. now rewrite J,Z.
      - unfold sending,buffer. rewrite J,Z. reflexivity.
      - unfold accept,buffer. rewrite J,Z. exact (buffered h k a (x/256) i W (proj2 B)).
    Qed.
    Lemma writing_beat h k a x bs tx f r :
      let s:=R 5 (length bs) h k a (unpack bs) x in
      bit 7 h=true -> (length bs<bytes h)%nat -> GuardShift.clean bs ->
      tx<256 -> timely s tx f ->
      respond dev m (Receiving (cmd h k a) bs) (tx,f,252)=Some r -> agrees s tx f r.
    Proof.
      intros s W L C V A. unfold respond. destruct (_ && _);[|discriminate].
      destruct (N.eqb_spec f 4) as [->|F];[|discriminate].
      assert (J:writing s=true) by exact W.
      assert (F:format s tx 4=true) by (unfold format,sending;rewrite J;reflexivity).
      assert (D:data s tx=unpack (bs++(@cons Wire.byte tx nil))).
      { unfold data. rewrite J. exact (GuardShift.load_ok _ _ C). }
      assert (T:transfer s=final s) by (unfold transfer;rewrite J;reflexivity).
      assert (Y:Nat.eqb (length (bs++(@cons Wire.byte tx nil))) (bytes h)=final s).
      { rewrite app_length,Nat.add_1_r. reflexivity. }
      unfold put_byte. cbv zeta. change (size (cmd h k a)) with (bytes h).
      rewrite Y. destruct (final s) eqn:K.
      - destruct (write dev m (cmd h k a) (unpack (bs++(@cons Wire.byte tx nil)))) as [u|] eqn:E.
        + intro B. injection B as <-. apply (admitted _ _ _ _ _ _ _ _ _ _ _ (word noise));
            try reflexivity;try assumption.
          * unfold effect_at,commit. rewrite J,D. change (query s) with (cmd h k a). now rewrite E.
          * unfold sending. now rewrite J.
          * unfold accept. rewrite J,K. apply PacketState.idle.
        + unfold Peripheral.failed. intro B. injection B as <-.
          apply blocked;try reflexivity;try assumption.
          unfold effect_at,commit. rewrite J,D. change (query s) with (cmd h k a). now rewrite E.
      - unfold Peripheral.ack. intro B. injection B as <-.
        apply quiet;try reflexivity;try assumption.
        + unfold sending. now rewrite J.
        + unfold accept. rewrite K,J. unfold data in D. rewrite J in D. rewrite D.
          assert (U:length (bs++(@cons Wire.byte tx nil))=S (length bs)) by (rewrite app_length;apply Nat.add_1_r).
          cbn [s head payload idx header beat fetching addr partial response Nat.eqb negb].
          rewrite <-U. apply PacketState.writer;[exact W| |now apply GuardShift.add_clean].
          apply Nat.eqb_neq in Y. change (length (bs++(@cons Wire.byte tx nil))<bytes h)%nat. lia.
    Qed.
    Theorem refine s l tx f oe r :
      represents s l -> timely s tx f -> respond dev m l (tx,f,oe)=Some r ->
      agrees s tx f r.
    Proof.
      intros U A D. pose proof D as V. unfold respond in V.
      destruct (_ && _) eqn:B;[|discriminate].
      rewrite andb_true_iff,N.eqb_eq,N.ltb_lt in B. destruct B as [-> B].
      destruct U.
      - now apply idle_beat.
      - exact (address_beat _ _ _ _ _ _ _ H H0 B D).
      - exact (reading _ _ _ _ _ _ _ H A D).
      - exact (draining _ _ _ _ _ _ _ _ H H0 D).
      - exact (writing_beat _ _ _ _ _ _ _ _ H H0 H1 B A D).
    Qed.
    Theorem wait s tx f :
      ~timely s tx f ->
      valid f=true /\ interrupted s tx f=false /\ halted f=false /\
      service io true boot s tx f m noise=Effect noise m [] /\
      log_of io true boot s tx f m noise=[] /\
      returned io true boot s tx f m noise=Closed.idle /\
      updated io true boot s tx f m noise=s.
    Proof.
      unfold timely. destruct (request true boot s tx f) eqn:Q;
        destruct (ready noise) eqn:W;try tauto;try (intros N;exfalso;apply N;congruence).
      intros _. destruct (offering _ _ _ _ _ Q) as [_ [V [_ [_ [_ [I H]]]]]].
      exact (conj V (conj I (conj H (paused _ _ _ _ _ _ _ _ Q W)))).
    Qed.
    Lemma decision s tx f : timely s tx f \/ ~timely s tx f.
    Proof.
      unfold timely. destruct (request true boot s tx f), (ready noise);intuition discriminate.
    Qed.
  End Beat.
End Serializer.
