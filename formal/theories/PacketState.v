(* SPDX-License-Identifier: Apache-2.0 *)
(* Relate physical guard registers to the logical packet in progress.
   Bits that are dead on the next edge may contain old data. *)
From WAFER Require Export GuardPort.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Words Peripheral PhysicalState Transactions GuardPort.
Module PacketState.
  Local Open Scope N_scope.
  Definition cmd h k a:=Command (clip 4 h) a (bytes h) k.
  Inductive represents:regs->link->Prop:=
  | idle h k a v x: represents (R 0 0 h k a v x) Idle
  | address h k x bs : (length bs<4)%nat -> GuardShift.clean bs ->
      represents (R (S (length bs)) 0 h k (GuardShift.place bs) 0 x)
        (Addr h k bs)
  | reader h k a x : bit 7 h=false ->
      represents (R 5 0 h k a 0 x) (First (cmd h k a))
  | stream i h k a x : bit 7 h=false -> (0<i<bytes h)%nat ->
      represents (R 5 i h k a 0 x) (Sending (Wire.le (bytes h-i) x))
  | writer h k a x bs : bit 7 h=true -> (length bs<bytes h)%nat -> GuardShift.clean bs ->
      represents (R 5 (length bs) h k a (unpack bs) x) (Receiving (cmd h k a) bs).
  Lemma initial:represents zero Idle.
  Proof. constructor. Qed.
  Lemma started h k a x : represents (R 5 0 h k a 0 x)
      (if bit 7 h then Receiving (cmd h k a) [] else First (cmd h k a)).
  Proof.
    destruct (bit 7 h) eqn:W;[apply (writer h k a x []);[exact W|exact (proj2 (GuardShift.length_ok h))|constructor]|now constructor].
  Qed.
  Lemma buffered h k a x i : bit 7 h=false -> (i<bytes h)%nat ->
    let stop:=Nat.eqb i (N.to_nat (field 4 3 h)) in
    represents (R (if stop then O else 5%nat) (if stop then O else S i) h k a 0 x)
      (drain (Wire.le (bytes h-S i) x)).
  Proof.
    intros W B stop. unfold stop. unfold bytes in *.
    destruct (Nat.eqb_spec i (N.to_nat (field 4 3 h))) as [E|E].
    - subst i. rewrite Nat.sub_diag. apply idle.
    - assert (A:(S i<S (N.to_nat (field 4 3 h)))%nat) by lia.
      assert (P:forall n v,(0<n)%nat -> drain (Wire.le n v)=Sending (Wire.le n v)).
      { intros [|n] v L;[lia|reflexivity]. }
      rewrite P by lia. apply stream;[exact W|unfold bytes;lia].
  Qed.
  Section Reply.
    Context {M:Type} (io:port M) (boot:bool).
    Definition matches s tx f m noise (r:reply M):=
      let out:=service io true boot s tx f m noise in
      let p:=pins out in
      interrupted s tx f=false /\
      match r with
      | Peripheral.Stop n=> halted f=true /\ tx=n /\ request true boot s tx f=false /\
          control true boot s tx f p=0 /\ receive true boot s tx f p=0 /\
          state out=m /\ log_of io true boot s tx f m noise=[] /\
          next true boot s tx f p=zero
      | Drive b c l u es=>halted f=false /\
          control true boot s tx f p=c /\ receive true boot s tx f p=b /\
          state out=u /\ log_of io true boot s tx f m noise=es /\
          represents (next true boot s tx f p) l
      end.
    Lemma quiet s tx f m noise l b :
      interrupted s tx f=false -> halted f=false -> valid f=true ->
      format s tx f=true -> transfer s=false ->
      (if sending s then buffer s noise mod 256 else 0)=b ->
      represents (accept s tx f noise) l ->
      matches s tx f m noise (Drive b 1 l m []).
    Proof.
      intros I H V F T R A.
      assert (B:bad boot s tx f=false) by (unfold bad;now rewrite F,T).
      assert (Q:request true boot s tx f=false) by (unfold request;now rewrite T,andb_false_r).
      unfold matches,log_of,service. rewrite Q. cbn [andb pins log state].
      unfold control,receive,next,error,GuardPort.ack. rewrite V,Q,B,I,H. now repeat split.
    Qed.
    Definition effect_at s tx m noise:=
      commit (Protection.limited boot io) m (writing s) (query s) (data s tx) noise.
    Theorem boundary s tx f m noise :
      valid f=true -> format s tx f=true -> transfer s=true ->
      (request true boot s tx f=true -> ready noise=true) ->
      let p:=sample io true boot s tx f m noise in let e:=effect_at s tx m noise in
      GuardPort.ack true boot s tx f p=true /\ error true boot s tx f p=fault (pins e) /\
      (fault (pins e)=false -> p=pins e) /\
      state (service io true boot s tx f m noise)=state e /\
      log_of io true boot s tx f m noise=log e.
    Proof.
      intros V F T Z. unfold effect_at,sample,log_of,error,GuardPort.ack,service.
      assert (B:bad boot s tx f=negb (allowed boot s)).
      { unfold bad. now rewrite F,T. }
      assert (Q:request true boot s tx f=allowed boot s).
      { unfold request. rewrite V,B,negb_involutive,T,andb_true_r. reflexivity. }
      rewrite Q in Z. rewrite Q,B,V.
      destruct (allowed boot s) eqn:A;unfold allowed in A.
      - rewrite (Z eq_refl). unfold commit. cbn [Protection.limited read write].
        destruct (writing s) eqn:W;rewrite A;[destruct (write io m (query s) (data s tx))|
          destruct (read io m (query s)) as [[u v]|]];now repeat split.
      - unfold commit. cbn [Protection.limited read write].
        destruct (writing s) eqn:W;rewrite A;repeat split;discriminate.
    Qed.
    Lemma blocked s tx f m noise q :
      interrupted s tx f=false -> halted f=false -> valid f=true ->
      format s tx f=true -> transfer s=true ->
      (request true boot s tx f=true -> ready noise=true) ->
      effect_at s tx m noise=refuse m q noise ->
      matches s tx f m noise (Drive 0 3 Idle m [Failed q]).
    Proof.
      intros I H V F T A E.
      destruct (boundary s tx f m noise V F T A) as [_ [G [_ [S L]]]].
      rewrite E in G,S,L. unfold matches. cbv zeta.
      destruct (GuardPort.failed true boot s tx f _ G) as [C [R X]].
      unfold sample in C,R,X. rewrite C,R,X. repeat split;try assumption. apply initial.
    Qed.
    Lemma admitted s tx f m noise u b l es x :
      interrupted s tx f=false -> halted f=false -> valid f=true ->
      format s tx f=true -> transfer s=true ->
      (request true boot s tx f=true -> ready noise=true) ->
      effect_at s tx m noise=Effect (Pins true false x) u es ->
      (if sending s then buffer s (Pins true false x) mod 256 else 0)=b ->
      represents (accept s tx f (Pins true false x)) l ->
      matches s tx f m noise (Drive b 1 l u es).
    Proof.
      intros I H V F T A E R K.
      destruct (boundary s tx f m noise V F T A) as [G [B [P [S L]]]].
      rewrite E in B,P,S,L. specialize (P eq_refl).
      unfold matches. cbv zeta. unfold next,control,receive. unfold sample in G,B,P.
      rewrite G,B,I,H,P. now repeat split.
    Qed.
  End Reply.
End PacketState.
