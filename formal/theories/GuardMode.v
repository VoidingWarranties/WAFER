(* SPDX-License-Identifier: Apache-2.0 *)
(* Controller pins and rising-edge behavior. The 4-bit phase is kept
   numeric to include all power-up states, even unused encodings. *)
From WAFER Require Export GuardLogic Handoff.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Words.
Module GuardMode.
  Local Open Scope N_scope.
  Record bank:= Bank {
    mode:N; completed:bool; status:N; packet:GuardPort.regs
  }.
  Record pins:= Pins {
    cold:bool; sealed:bool; prepared:bool; approved:bool; start:bool;
    launch:bool; tx:N; flags:N; record_port:GuardPort.reply_pins
  }.
  Definition reset:=Bank 0 false 0 GuardPort.zero.
  Definition running b:=(mode b=?3) || (mode b=?7) || (mode b=?11).
  Definition live p:=cold p && sealed p.
  Definition active b p:=live p && running b.
  Definition boot b p:=live p && (1<=?mode b) && (mode b<=?3).
  Definition starting b p:=live p && (5<=?mode b) && (mode b<=?7).
  Definition preparing b p:=live p && (mode b=?4).
  Definition published b p:=live p && (8<=?mode b) && (mode b<=?11).
  Definition ready b p:=live p && (mode b=?8).
  Definition aborted b p:=cold p && (mode b=?12).
  Definition halt p:=GuardPort.halted (flags p).
  Definition trapped p:=PhysicalState.bit 6 (flags p).
  Definition interrupt b p:=running b && GuardPort.interrupted (packet b) (tx p) (flags p).
  Definition action b p:=
    if (negb (mode b=?0) && negb (sealed p)) || interrupt b p then Handoff.Fault else
    if (mode b=?0) && sealed p then Handoff.Seal else
    if (mode b=?4) && prepared p then
       if negb (approved p) then Handoff.Fault else
       if start p then Handoff.WithStart else Handoff.Commit
    else if running b && halt p then if trapped p then Handoff.Trap else Handoff.Success
    else if ready b p && launch p then Handoff.Launch else Handoff.Quiet.
  Definition latched b p:=active b p && (mode b=?11) && halt p && negb (interrupt b p).
  Definition arg a:=N.of_nat (Handoff.arg a).
  Definition code t:=N.of_nat (Handoff.key t).
  Definition in_phase b t:=mode b=code t.
  Definition phase b p:=
    if cold p then GuardBits.select (8*N.to_nat (mode b)+Handoff.arg (action b p)) else 0.
  Definition report b p:=
    if cold p then
      if negb (mode b=?12) && (arg (action b p)=?7) then 10
      else if active b p && halt p then tx p else status b
    else 0.
  Definition advance b p:=GuardPort.next (active b p) (boot b p)
    (packet b) (tx p) (flags p) (record_port p).
  Definition tick b p:=Bank (phase b p) (latched b p) (report b p) (advance b p).
  Definition issue b p:=
    GuardPort.request (active b p) (boot b p) (packet b) (tx p) (flags p).
  Definition receive b p:=
    GuardPort.receive (active b p) (boot b p) (packet b) (tx p) (flags p) (record_port p).
  Definition handshake b p:=
    GuardPort.control (active b p) (boot b p) (packet b) (tx p) (flags p) (record_port p).
  Theorem cold_reset b p : cold p=false ->
    tick b p=reset /\ active b p=false /\ published b p=false /\ issue b p=false.
  Proof.
    intros C. unfold tick,phase,latched,report,advance,issue,published,active,live.
    rewrite C. now repeat split.
  Qed.
  Theorem transition b p t :
    in_phase b t -> cold p=true -> in_phase (tick b p) (Handoff.next t (action b p)).
  Proof.
    unfold in_phase. intros T C. cbn [tick mode]. unfold phase. rewrite C.
    rewrite T at 1. unfold code at 1. rewrite Nat2N.id. apply GuardBits.selected.
  Qed.
  Theorem revoked b p t :
    in_phase b t -> cold p=true -> sealed p=false -> t<>Handoff.Idle ->
    in_phase (tick b p) Handoff.Aborted /\ advance b p=GuardPort.zero /\
    issue b p=false /\ active b p=false /\ published b p=false.
  Proof.
    intros T C L N. pose proof (transition _ _ _ T C) as A.
    assert (F:action b p=Handoff.Fault).
    { unfold action. unfold in_phase in T. rewrite L,T.
      destruct t;[contradiction|..];reflexivity. }
    rewrite F in A. split;[exact A|]. unfold advance,issue,active,published,live.
    rewrite C,L. now repeat split.
  Qed.
  Lemma publication b p t :
    in_phase b t -> live p=true ->
    published b p=Handoff.published t /\ boot b p=Handoff.private t.
  Proof. unfold in_phase,published,boot. intros T L. rewrite T,L. destruct t;now split. Qed.
  Definition delta (b:bank) (history:list pins):=fold_left tick history b.
  Fixpoint actions b ps:=
    match ps with []=>[]|p::ps=>action b p::actions (tick b p) ps end.
  Theorem generation b t ps :
    in_phase b t -> Forall (fun p=>cold p=true) ps ->
    in_phase (delta b ps) (Handoff.run t (actions b ps)).
  Proof.
    intros T C. revert t b T. induction C as [|p ps H K IH];intros t b T;[exact T|].
    exact (IH _ _ (transition b p t T H)).
  Qed.
  Theorem history ps p :
    Forall (fun q=>cold q=true) ps -> published (delta reset ps) p=true ->
    let es:=actions reset ps in
    Handoff.count Handoff.sealed Handoff.Idle es=1%nat /\
    Handoff.count Handoff.loaded Handoff.Idle es=1%nat /\
    Handoff.count Handoff.commits Handoff.Idle es=1%nat /\
    (Handoff.count Handoff.starts Handoff.Idle es<=1)%nat /\
    Handoff.count Handoff.finishes Handoff.Idle es=1%nat.
  Proof.
    intros C B es.
    assert (L:live p=true) by (unfold published in B;rewrite !andb_true_iff in B;tauto).
    apply Handoff.publication. unfold es. rewrite <-(proj1 (publication _ _ _
      (generation reset Handoff.Idle ps eq_refl C) L)). exact B.
  Qed.
  Definition registers b:=
    let r:=packet b in
    [(1%nat,flag (completed b));(8%nat,status b);(8%nat,GuardPort.header r);
     (1%nat,flag (GuardPort.fetching r));(32%nat,GuardPort.addr r);(4%nat,mode b);
     (3%nat,N.of_nat (GuardPort.beat r));(3%nat,N.of_nat (GuardPort.idx r));
     (64%nat,GuardPort.partial r);(56%nat,GuardPort.response r)].
  Definition ports b p:=
    let r:=packet b in
    [(8%nat,receive b p);(2%nat,handshake b p);
     (1%nat,flag (active b p));(1%nat,flag (boot b p));(1%nat,flag (starting b p));
     (1%nat,flag (preparing b p));(1%nat,flag (published b p));(1%nat,flag (ready b p));
     (1%nat,flag (aborted b p));(1%nat,flag (completed b));(8%nat,status b);
     (1%nat,flag (issue b p));(8%nat,GuardPort.header r);(1%nat,flag (GuardPort.fetching r));
     (32%nat,GuardPort.addr r);(64%nat,GuardPort.data r (tx p))].
  Definition edge b p:=flat_map BitNet.encode (registers (tick b p)++ports b p).
End GuardMode.
