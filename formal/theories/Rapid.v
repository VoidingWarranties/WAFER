(* SPDX-License-Identifier: Apache-2.0 *)
(* Recover the fast replay frame without constructing a list of all
   register values at each idle or packet transition. *)
From Sable Require Export QuickClock.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Processor Words Mirror PhysicalState Peripheral.
Module Rapid.
  Local Open Scope N_scope.
  Local Notation get:=BankArray.read.
  Definition magnitude (n:nat):=8*N.of_nat n.
  Definition reduce n v:=N.land v (N.ones (magnitude n)).
  Definition upper n v:=N.shiftr v (magnitude n).
  Lemma power n:2^magnitude n=Octets.radix n.
  Proof. unfold magnitude. now rewrite N.pow_mul_r. Qed.
  Lemma low n v:reduce n v=v mod Octets.radix n.
  Proof. unfold reduce. now rewrite N.land_ones,power. Qed.
  Lemma high n v:upper n v=v / Octets.radix n.
  Proof. unfold upper. now rewrite N.shiftr_div_pow2,power. Qed.
  Definition fetch r:=(Quick.lowbits 4 (get r Header)=?1) && (get r Resume=?number Decode).
  Definition bytes r:=S (N.to_nat (Quick.slice 4 3 (get r Header))).
  Definition cmd r:=Command (Quick.lowbits 4 (get r Header)) (get r Address) (bytes r) (fetch r).
  Lemma opcode r:fetch r=BusStep.fetch (BankArray.view r).
  Proof.
    unfold fetch,BusStep.fetch. rewrite !BankArray.link,Quick.mask. unfold field.
    change (modulus O) with 1. now rewrite N.div_1_r.
  Qed.
  Lemma width r:bytes r=Peripheral.bytes (BankArray.view r Header).
  Proof. unfold bytes. now rewrite BankArray.link,Quick.shift. Qed.
  Lemma request r:cmd r=Packet.cmd (BankArray.view r).
  Proof. unfold cmd. now rewrite !BankArray.link,Quick.mask,width,opcode. Qed.
  Definition ok r:=
    let h:=get r Header in
    (get r NState=?0) && (get r Done=?0) && (h<?256) &&
    legal (Quick.slice 4 3 h) && (Quick.lowbits 4 h<=?10) &&
    (negb (fetch r) || (h=?1)) && (get r Address<?2^32) && (get r Data<?2^64).
  Lemma valid r:ok r=Burst.ok (BankArray.view r).
  Proof.
    unfold ok. now rewrite !BankArray.link,Quick.mask,Quick.shift,opcode.
  Qed.
  Definition incoming r v:=BankArray.patch r (get r Resume) v 0.
  Definition sent r:=reduce (bytes r) (get r Data).
  Definition outgoing r:=let n:=bytes r in BankArray.patch r (get r Resume)
    (upper n (get r Data)) (Quick.lowbits 3 (N.of_nat n)).
  Lemma send r:sent r=WritePacket.sent (BankArray.view r).
  Proof. unfold sent. now rewrite width,BankArray.link,low. Qed.
  Lemma recv r v:BankArray.shape r ->
    BankArray.view (incoming r v)=ReadPacket.finish (BankArray.view r) v.
  Proof. intro H. unfold incoming. now rewrite BankArray.stage,BankArray.link. Qed.
  Lemma transmit r:BankArray.shape r ->
    BankArray.view (outgoing r)=WritePacket.finish (BankArray.view r).
  Proof.
    intro H. unfold outgoing. now rewrite BankArray.stage,width,!BankArray.link,high,Quick.mask.
  Qed.
  Local Opaque QuickClock.tick Machine.step BatchClock.tick BankArray.view.
  Section Replayer.
    Context {A:Type} (io:port A).
    Record frame:=Frame {bank:A; regs:BankArray.table; elapsed:N}.
    Definition view b:=Burst.Frame (bank b) (BankArray.view (regs b)) (elapsed b).
    Definition stopped b:=get (regs b) State=?number Halt.
    Lemma halt b:stopped b=Burst.stopped (view b).
    Proof. unfold stopped. now rewrite BankArray.link. Qed.
    Definition transfer b:option frame:=
      let s:=regs b in let m:=bank b in let t:=elapsed b in let q:=cmd s in
      if PhysicalState.bit 7 (get s Header) then
        match write io m q (sent s) with
        | Some w=>Some (Frame w (outgoing s) (t+(5+N.of_nat (bytes s))))
        | None=>None end
      else
        match read io m q with
        | Some (w,v)=>if v<?Octets.radix (bytes s)
          then Some (Frame w (incoming s v) (t+13)) else None
        | None=>None end.
    Definition single b:=
      let s:=regs b in let y:=get s State in
      if y=?number Head then if ok s then transfer b else None
      else if Cycle.bus y then None
      else if stopped b then Some b
      else Some (Frame (bank b) (QuickClock.tick s) (N.succ (elapsed b))).
    Definition advance (f:frame->option frame) r:=
      match r with
      | None=>None
      | Some v=>if stopped v then Some v else f v end.
    Fixpoint tree (p:positive) b:option frame:=
      match p with
      | xH=>single b
      | xO q=>advance (tree q) (tree q b)
      | xI q=>advance single (advance (tree q) (tree q b)) end.
    Definition replay n b:=match n with 0=>Some b|N.pos p=>tree p b end.
    Definition run fuel m:=
      match replay fuel (Frame m BankArray.blank 0) with
      | Some b=>if stopped b && (get (regs b) Status<?256) then
        Some (bank b,get (regs b) Status,N.succ (elapsed b)) else None
      | _=>None end.
    Definition sim (f:frame->option frame) (g:Burst.frame A->option (Burst.frame A)):=
      forall b t,BankArray.shape (regs b) -> f b=Some t ->
        BankArray.shape (regs t) /\ g (view b)=Some (view t).
    Theorem movement:sim transfer (Burst.transfer io).
    Proof.
      intros b t H. unfold transfer,Burst.transfer. cbn [view Burst.regs Burst.bank Burst.elapsed].
      rewrite request,BankArray.link,send,width. unfold WritePacket.width.
      destruct (PhysicalState.bit _ _).
      - destruct (write _ _ _ _);[|discriminate]. intro E. injection E as <-.
        split;[now apply BankArray.fitted|]. unfold view. cbn [bank regs elapsed]. now rewrite transmit.
      - destruct (read _ _ _) as [[v x]|];[|discriminate].
        destruct (x<?_);[|discriminate]. intro E. injection E as <-.
        split;[now apply BankArray.fitted|]. unfold view. cbn [bank regs elapsed]. now rewrite recv.
    Qed.
    Theorem one:sim single (Burst.single io).
    Proof.
      intros b t H. unfold single,Burst.single. cbn [view Burst.regs Burst.bank Burst.elapsed].
      rewrite BankArray.link,valid,halt. destruct (_=?number Head).
      - destruct (Burst.ok _);[exact (movement _ _ H)|discriminate].
      - destruct (Cycle.bus _);[discriminate|]. destruct (Burst.stopped _).
        + intro E. injection E as <-. exact (conj H eq_refl).
        + intro E. injection E as <-. destruct (QuickClock.execute _ H) as [U V].
          split;[exact U|]. unfold view. cbn [bank regs elapsed]. rewrite V,BatchClock.next. reflexivity.
    Qed.
    Lemma twice f g h k:sim f h -> sim g k ->
      sim (fun b=>advance g (f b)) (fun v=>Burst.advance k (h v)).
    Proof.
      intros F G b t H. unfold advance,Burst.advance.
      destruct (f b) as [u|] eqn:J;[|discriminate].
      destruct (F _ _ H J) as [B C]. rewrite C,halt.
      destruct (Burst.stopped _);[intro E;injection E as <-;exact (conj B eq_refl)|exact (G _ _ B)].
    Qed.
    Theorem many n:sim (replay n) (Burst.replay io n).
    Proof.
      destruct n as [|p].
      - intros b t H K. injection K as <-. exact (conj H eq_refl).
      - cbn [replay Burst.replay]. induction p as [p IH|p IH|];intros b t H;cbn [tree Burst.tree].
        + exact (twice _ _ _ _ (twice _ _ _ _ IH IH) one b t H).
        + exact (twice _ _ _ _ IH IH b t H).
        + exact (one b t H).
    Qed.
    Theorem refine fuel m v:run fuel m=Some v -> Burst.run io fuel m=Some v.
    Proof.
      unfold run,Burst.run. destruct (replay _ _) as [b|] eqn:E;[|discriminate].
      pose proof (proj2 (many fuel (Frame m BankArray.blank 0) b BankArray.size E)) as K.
      unfold view in K at 1. cbn [bank regs elapsed] in K. rewrite BankArray.zero in K.
      rewrite K,halt,BankArray.link. auto.
    Qed.
  End Replayer.
End Rapid.
