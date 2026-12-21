(* SPDX-License-Identifier: Apache-2.0 *)
(* Wiring of the interface between the AIGER guard, macro pads and RAM.
   RX and TX are least significant bit first. The six output flags
   occupy bits 7:2 on the physical bidirectional bus. *)
From WAFER Require Export GuardRun.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Words BitNet.
Module GuardBus.
  Local Open Scope N_scope.
  Definition field w i bs:=num (pin w i) (GuardRun.view bs).
  Lemma packed n (f:frame) i:vect_to_list (Pins.pack n f i)=map f (seq i n).
  Proof. revert i. induction n;intros i;[reflexivity|].
    change (f i::vect_to_list (Pins.pack n f (S i))=f i::map f (seq (S i) n)).
    now rewrite IHn.
  Qed.
  Lemma cut w a bs : field w (length a) (a++bs)=field w 0 bs.
  Proof.
    unfold field. cbn [pin num]. f_equal. apply vect_to_list_inj. rewrite !packed.
    induction a as [|x xs IH];[reflexivity|].
    cbn [length]. rewrite <-seq_shift,map_map. exact IH.
  Qed.
  Lemma unpack n x xs :field n 0 (encode (n,x)++xs)=clip n x.
  Proof.
    unfold field. cbn [pin num]. unfold clip,modulus. rewrite <-Bits.to_N_of_N_mod.
    f_equal. apply vect_to_list_inj. rewrite packed.
    change (map (GuardRun.view (encode (n,x)++xs)) (seq 0 n)=encode (n,x)).
    rewrite <-(vect_to_list_length (Bits.of_N n x)) at 2. apply GuardRun.take.
  Qed.
  Lemma drops w n x xs i :
    field w (n+i) (encode (n,x)++xs)=field w i xs.
  Proof.
    assert (E:forall bs,field w (length bs+i) (bs++xs)=field w i xs).
    { intro bs. unfold field. cbn [pin num]. f_equal. apply vect_to_list_inj.
      rewrite !packed. induction bs as [|b bs IH];[reflexivity|].
      cbn [length Nat.add]. rewrite <-seq_shift,map_map. exact IH. }
    specialize (E (encode (n,x))). unfold encode in E. now rewrite vect_to_list_length in E.
  Qed.
  Lemma skip w i b bs: field w (S i) (b::bs)=field w i bs.
  Proof.
    unfold field. cbn [pin num]. f_equal. apply vect_to_list_inj. rewrite !packed.
    rewrite <-seq_shift,map_map. reflexivity.
  Qed.
  Lemma bit_skip n x i bs:
    nth (n+i) (encode (n,x)++bs) false=nth i bs false.
  Proof.
    replace (n+i)%nat with (length (encode (n,x))+i)%nat
      by (unfold encode;now rewrite vect_to_list_length).
    rewrite app_nth2 by lia. now rewrite Nat.add_sub_swap,Nat.sub_diag by lia.
  Qed.
  Definition present (clk:bool) (p:GuardMode.pins) :=
    let r:=GuardMode.record_port p in
    clk::GuardMode.cold p::GuardMode.sealed p::GuardMode.prepared p::GuardMode.approved p::GuardMode.start p::GuardMode.launch p::
    (encode (8%nat,GuardMode.tx p)++encode (6%nat,GuardMode.flags p/4)++
       GuardPort.ready r::GuardPort.fault r::(encode (64%nat,GuardPort.word r)++[])).
  Definition supply clk p:=GuardRun.view (present clk p).
  Definition fits p:=GuardMode.tx p<256 /\ GuardMode.flags p<256 /\ GuardMode.flags p mod 4=0 /\
    GuardPort.word (GuardMode.record_port p)<2^64.
  Lemma read u:GuardRun.read u=GuardWords.input u.
  Proof. reflexivity. Qed.
  Lemma wiring xs: GuardWords.input (GuardRun.view xs)=
    GuardMode.Pins (nth 1 xs false) (nth 2 xs false) (nth 3 xs false) (nth 4 xs false)
      (nth 5 xs false) (nth 6 xs false) (field 8 7 xs) (N.shiftl (field 6 15 xs) 2)
      (GuardPort.Pins (nth 21 xs false) (nth 22 xs false) (field 64 23 xs)).
  Proof.
    unfold field,GuardRun.view,GuardWords.input,GuardWords.reply,GuardLogic.tx,GuardLogic.flags,GuardLogic.resp_data. reflexivity.
  Qed.
  Local Opaque encode field.
  Theorem connection clk p: fits p -> GuardRun.read (supply clk p)=p.
  Proof.
    intros [T [F [E H]]].
    unfold supply. rewrite read,wiring.
    unfold present. rewrite !skip. cbn [nth].
    rewrite unpack,(drops 6 8 _ _ 0),unpack,(drops 64 8 _ _ 8),(drops 64 6 _ _ 2),
      !skip,unpack.
    rewrite (bit_skip 8 _ 6),(bit_skip 8 _ 7),(bit_skip 6 _ 0),(bit_skip 6 _ 1).
    unfold clip. rewrite N.shiftl_mul_pow2.
    change (modulus 8) with 256. change (modulus 6) with 64.
    change (modulus 64) with (2^64). change (2^2) with 4.
    rewrite (N.mod_small _ _ T),(N.mod_small _ _ H),(N.mod_small _ 64) by (apply N.Div0.div_lt_upper_bound;exact F).
    pose proof (N.div_mod (GuardMode.flags p) 4 ltac:(discriminate)).
    replace (GuardMode.flags p/4*4) with (GuardMode.flags p) by lia.
    destruct p as [a b c d e f g h [i j k]]. reflexivity.
  Qed.
  Record offer:=Offer {
    valid:bool; header:N; fetch:bool; address:N; write_data:N
  }.
  Definition request ys:=Offer (nth 26 ys false) (field 8 27 ys) (nth 35 ys false)
    (field 32 36 ys) (field 64 68 ys).
  Definition reset:Processor.inputs:=fun i=>Bits.of_N (input_width i) 0.
  Definition reply ys:=if nth 10 ys false then Cycle.pads (field 8 0 ys) (field 2 8 ys) else reset.
  Definition command b p:=let s:=GuardMode.packet b in
    Offer (GuardMode.issue b p) (GuardPort.header s) (GuardPort.fetching s) (GuardPort.addr s) (GuardPort.data s (GuardMode.tx p)).
  Definition pads b p:=if GuardMode.active b p then Cycle.pads (GuardMode.receive b p) (GuardMode.handshake b p) else reset.
  Lemma flag_pin x bs:nth 0 (encode (1%nat,flag x)++bs) false=x.
  Proof. destruct x;reflexivity. Qed.
  Local Ltac fields :=
    repeat first [rewrite unpack|rewrite flag_pin|
      match goal with
      | |-context [field ?w ?i (encode (?n,?x)++?bs)] =>
        let k:=eval compute in (i-n)%nat in let A:=fresh in pose proof (drops w n x bs k) as A; cbn [Nat.add] in A; rewrite A;clear A
      | |-context [nth ?i (encode (?n,?x)++?bs) false] =>
        let k:=eval compute in (i-n)%nat in let A:=fresh in pose proof (bit_skip n x k bs) as A; cbn [Nat.add] in A; rewrite A;clear A
      end].
  Lemma connector b p:
    let y:=GuardRun.out b p in
    reply y=(if GuardMode.active b p then Cycle.pads (clip 8 (GuardMode.receive b p)) (clip 2 (GuardMode.handshake b p)) else reset) /\
    request y=Offer (GuardMode.issue b p) (clip 8 (GuardPort.header (GuardMode.packet b))) (GuardPort.fetching (GuardMode.packet b))
        (clip 32 (GuardPort.addr (GuardMode.packet b))) (clip 64 (GuardPort.data (GuardMode.packet b) (GuardMode.tx p))).
  Proof.
    cbv zeta. unfold GuardRun.out,GuardMode.ports,reply,request.
    cbn [flat_map]. fields. now split.
  Qed.
  Lemma clipped n (x:wire n) f:clip n (num x f)=num x f.
  Proof. apply N.mod_small,GuardRange.num_bound. Qed.
  Lemma realized f:
    let b:=GuardWords.state f in let p:=GuardWords.input f in let y:=GuardRun.out b p in
    reply y=pads b p /\ request y=command b p.
  Proof.
    destruct (connector (GuardWords.state f) (GuardWords.input f)) as [A B].
    cbv zeta in *. unfold pads,command.
    rewrite A,B,<-GuardWords.output,<-GuardWords.handshake.
    change (GuardPort.header (GuardMode.packet (GuardWords.state f))) with (num GuardLogic.header f).
    change (GuardPort.addr (GuardMode.packet (GuardWords.state f))) with (num GuardLogic.addr f).
    change (GuardPort.data (GuardMode.packet (GuardWords.state f)) (GuardMode.tx (GuardWords.input f)))
      with (GuardPort.data (GuardWords.serializer f) (num GuardLogic.tx f)).
    rewrite <-GuardWords.data. repeat rewrite clipped. now split.
  Qed.
  Theorem endpoints clk q p : fits p ->
    let y:=GuardRun.output q (supply clk p) in
    reply y=pads (GuardRun.restore q) p /\ request y=command (GuardRun.restore q) p.
  Proof.
    intro A. cbv zeta. rewrite GuardRun.visible,connection by assumption.
    pose proof (realized (GuardRun.pins (supply clk p) q)) as W.
    cbv zeta in W. now rewrite GuardRun.regs,GuardRun.inputs,connection in W by assumption.
  Qed.
  Theorem advance clk q p:fits p -> GuardRun.sane q ->
    let u:=GuardRun.latch q (supply clk p) in
    GuardRun.restore u=GuardMode.tick (GuardRun.restore q) p /\ GuardRun.sane u.
  Proof.
    intros H C. pose proof (GuardRun.feedback q (supply clk p) C) as W.
    now rewrite connection in W by assumption.
  Qed.
End GuardBus.
