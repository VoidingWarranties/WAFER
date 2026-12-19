(* SPDX-License-Identifier: Apache-2.0 *)
(* Accelerated replay, checked against the real path relation.
   A complete packet may be reduced in one computation step. All
   clock counts include header, address, payload and padding cycles. *)
From Sable Require Export Machine BatchClock RamPort Protection.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Processor Words Mirror PhysicalState Peripheral.
Module Burst.
  Local Open Scope N_scope.
  Local Opaque PhysicalState.tick PhysicalState.observe BatchClock.tick Peripheral.respond.
  Definition ok (s:file):=
    let h:=s Header in
    (s NState=?0) && (s Done=?0) && (h<?256) &&
    legal (field 4 3 h) && (clip 4 h<=?10) &&
    (negb (BusStep.fetch s) || (h=?1)) &&
    (s Address<?2^32) && (s Data<?2^64).
  Lemma valid s:s State=number Head -> ok s=true -> Packet.formed s.
  Proof.
    unfold ok. rewrite !andb_true_iff,!N.eqb_eq,!N.ltb_lt,!N.leb_le.
    intros S [[[[[[[N D] H] L] K] F] A] V].
    constructor;try assumption;[now split|]. intro E. rewrite E in F. now apply N.eqb_eq.
  Qed.
  Record frame (A:Type):=Frame {bank:A;regs:file; elapsed:N}.
  Arguments Frame {_} _ _ _.
  Arguments bank {_} _.
  Arguments regs {_} _.
  Arguments elapsed {_} _.
  Definition stopped {A} (b:frame A):=regs b State=?number Halt.
  Section Engine.
    Context {A:Type} (io:port A).
    Definition transfer (b:frame A):option (frame A):=
      let s:=regs b in let m:=bank b in let t:=elapsed b in let q:=Packet.cmd s in
      if bit 7 (s Header) then
        match write io m q (WritePacket.sent s) with
        | Some w=>Some (Frame w (WritePacket.finish s) (t+(5+N.of_nat (WritePacket.width s))))
        | None=>None end
      else
        match read io m q with
        | Some (w,v)=>if v<?Octets.radix (bytes (s Header))
          then Some (Frame w (ReadPacket.finish s v) (t+13)) else None
        | None=>None end.
    Definition single (b:frame A):=
      let s:=regs b in
      if s State=?number Head then if ok s then transfer b else None
      else if Cycle.bus (s State) then None
      else if stopped b then Some b
      else Some (Frame (bank b) (BatchClock.tick s Closed.idle) (N.succ (elapsed b))).
    Definition advance (f:frame A->option (frame A)) (r:option (frame A)):=
      match r with
      | None=>None
      | Some v=>if stopped v then Some v else f v end.
    Fixpoint tree (p:positive) (b:frame A):option (frame A):=
      match p with
      | xH=>single b
      | xO q=>advance (tree q) (tree q b)
      | xI q=>advance single (advance (tree q) (tree q b)) end.
    Definition replay n b:=match n with 0=>Some b|N.pos p=>tree p b end.
    Definition run fuel m:=
      match replay fuel (Frame m empty 0) with
      | Some b=>if stopped b && (regs b Status<?256) then
        Some (bank b,regs b Status,N.succ (elapsed b)) else None
      | _=>None end.
  End Engine.
  Lemma restrict {A B} P (fast:port A) (model:port B) boot:
    RamPort.refines P fast model ->
    RamPort.refines P (Protection.limited boot fast) (Protection.limited boot model).
  Proof.
    intro H. constructor.
    - intros m u q Y. cbn [Protection.limited read]. destruct (Protection.allowed _ _ _);
        [exact (RamPort.reads _ _ _ H _ _ _ Y)|exact I].
    - intros m u q v Y. cbn [Protection.limited write]. destruct (Protection.allowed _ _ _);
        [exact (RamPort.writes _ _ _ H _ _ _ _ Y)|exact I].
  Qed.
  Section Sound.
    Context {A B:Type} (P:A->B->Prop) (fast:port A) (model:port B).
    Hypothesis H:RamPort.refines P fast model.
    Definition path (b t:frame A):=forall v,P (bank b) v ->
      exists w n log,P (bank t) w /\ elapsed t=elapsed b+N.of_nat n /\
        Path.moves model v Idle (regs b) n log w Idle (regs t).
    Lemma empty_path b:path b b.
    Proof. intros v D. exists v,O,[]. split;[exact D|]. split;[lia|exact Path.empty]. Qed.
    Lemma append b t u:path b t -> path t u -> path b u.
    Proof.
      intros E F v D. destruct (E _ D) as [w [n [es [K [L J]]]]].
      destruct (F _ K) as [y [k [fs [R [G Q]]]]].
      exists y,(n+k)%nat,(es++fs). split;[exact R|]. split;[lia|exact (Path.compose J Q)].
    Qed.
    Local Opaque Packet.cmd WritePacket.sent WritePacket.finish ReadPacket.finish.
    Lemma packet b t:Packet.formed (regs b) -> transfer fast b=Some t -> path b t.
    Proof.
      intros V. unfold transfer. set (q:=Packet.cmd (regs b)).
      destruct (bit 7 _) eqn:W.
      - destruct (write fast _ _ _) as [x|] eqn:E;[|discriminate]. intro T. injection T as <-.
        intros v Y. pose proof (RamPort.writes _ _ _ H _ _ q (WritePacket.sent (regs b)) Y) as K.
        rewrite E in K. destruct (write model _ _ _) as [y|] eqn:J;[|contradiction].
        exists y,(5+WritePacket.width (regs b))%nat,[Write q (WritePacket.sent (regs b))].
        split;[exact K|]. split;[rewrite Nat2N.inj_add;reflexivity|exact (WritePacket.success _ _ V W _ _ J)].
      - destruct (read fast _ _) as [[x a]|] eqn:E;[|discriminate].
        destruct (a<?_) eqn:B0;[apply N.ltb_lt in B0|discriminate]. intro T. injection T as <-.
        intros v Y. pose proof (RamPort.reads _ _ _ H _ _ q Y) as K.
        rewrite E in K. destruct (read model _ _) as [[y c]|] eqn:J;[|contradiction].
        cbn [RamPort.both fst snd] in K. destruct K as [R <-].
        exists y,13%nat,[Read q a]. split;[exact R|]. split;
          [reflexivity|exact (ReadPacket.success _ _ V W _ _ _ J B0)].
    Qed.
    Theorem one b t:single fast b=Some t -> path b t.
    Proof.
      unfold single. destruct (regs b State=?number Head) eqn:S0.
      - apply N.eqb_eq in S0. destruct (ok _) eqn:E;[exact (packet _ _ (valid _ S0 E))|discriminate].
      - destruct (Cycle.bus _) eqn:F;[discriminate|]. destruct (stopped b) eqn:K.
        + intro T. injection T as <-. apply empty_path.
        + intro T. injection T as <-. unfold stopped in K. apply N.eqb_neq in K.
          intros v V. exists v,1%nat,[]. split;[exact V|]. split;[cbn [elapsed];lia|].
          apply Path.internal;[exact F|exact K|exact (eq_sym (BatchClock.next _ _))].
    Qed.
    Definition correct (f:frame A->option (frame A)):=forall b t,f b=Some t -> path b t.
    Lemma twice f g:correct f -> correct g -> correct (fun b=>advance g (f b)).
    Proof.
      intros F G b t. unfold advance. destruct (f b) as [u|] eqn:E;[|discriminate].
      destruct (stopped u);[intro T;injection T as <-;exact (F _ _ E)|].
      intro K. exact (append _ _ _ (F _ _ E) (G _ _ K)).
    Qed.
    Theorem many n:correct (replay fast n).
    Proof.
      destruct n as [|p].
      - intros b t K. injection K as <-. apply empty_path.
      - cbn [replay]. induction p as [p IH|p IH|];unfold correct;intros b t;cbn [tree].
        + exact (twice (fun u=>advance (tree fast p) (tree fast p u)) (single fast)
            (twice _ _ IH IH) one b t).
        + exact (twice _ _ IH IH b t).
        + exact (one b t).
    Qed.
    Local Transparent Peripheral.respond.
    Lemma halt s v:s State=number Halt -> s Status<?256=true ->
      Closed.run model 1 v Idle s=Some (Closed.finish v (s Status)).
    Proof.
      intros S V. cbn [Closed.run]. rewrite BusStep.status by exact S.
      unfold respond. rewrite V. destruct (N.eqb_spec (s Status) 0) as [->|N];[reflexivity|].
      reflexivity.
    Qed.
    Theorem sound fuel m v w c n:P m v -> run fast fuel m=Some (w,c,n) ->
      exists z,Closed.run model (N.to_nat n) v Idle empty=Some z /\
        P w (Closed.state z) /\ Closed.status z=c /\ N.of_nat (Closed.clocks z)=n.
    Proof.
      intros V. unfold run. destruct (replay _ _ _) as [b|] eqn:J;[|discriminate].
      destruct (_ && _) eqn:A0;[|discriminate].
      intro E. injection E as <- <- <-. unfold stopped in A0.
      rewrite andb_true_iff,N.eqb_eq in A0. destruct A0 as [F T].
      destruct (many fuel _ _ J _ V) as [u [j [es [R [K Y]]]]].
      change (elapsed b=N.of_nat j) in K. rewrite K,N2Nat.inj_succ,Nat2N.id.
      replace (S j) with (j+1)%nat by lia.
      exists (Path.add j es (Closed.finish u (regs b Status))).
      split;[exact (Path.completes _ _ _ _ _ _ _ _ _ _ _ Y (halt _ _ F T))|].
      split;[exact R|]. split;[reflexivity|]. cbn [Path.add Closed.finish Closed.clocks]. lia.
    Qed.
  End Sound.
End Burst.
