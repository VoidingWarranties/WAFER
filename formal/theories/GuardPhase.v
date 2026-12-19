(* SPDX-License-Identifier: Apache-2.0 *)
(* The idle, preparation and reset interlocks do not depend on any
   signal returned by the core, even immediately after power-up. *)
From Sable Require Export GuardBus.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Words BitNet.
Module GuardPhase.
  Local Open Scope N_scope.
  Local Opaque GuardRun.latch GuardRun.restore GuardRun.output.
  Definition executing t:=
    match t with Handoff.Boot|Handoff.Start|Handoff.Call=>true|_=>false end.
  Definition linked q t s:=
    GuardRun.sane q /\ GuardMode.in_phase (GuardRun.restore q) t /\ GuardMode.packet (GuardRun.restore q)=s.
  Definition clean q t:=linked q t GuardPort.zero.
  Definition ready u:=GuardMode.live (GuardRun.read u)=true.
  Definition idle t p:=
    match t with
    | Handoff.Idle=>Handoff.Seal
    | Handoff.Prepare=>if GuardMode.prepared p then
      if GuardMode.approved p then (if GuardMode.start p then Handoff.WithStart else Handoff.Commit)
      else Handoff.Fault
      else Handoff.Quiet
    | Handoff.Ready=>if GuardMode.launch p then Handoff.Launch else Handoff.Quiet
    | _=>Handoff.Quiet end.
  Lemma enabled b p t:
    GuardMode.in_phase b t -> GuardMode.live p=true ->
    GuardMode.active b p=executing t /\ GuardMode.running b=executing t.
  Proof.
    unfold GuardMode.active,GuardMode.in_phase,GuardMode.running. intros E L. rewrite E,L.
    destruct t;now split.
  Qed.
  Lemma idle_action b p t:
    GuardMode.in_phase b t -> GuardMode.live p=true -> executing t=false -> GuardMode.action b p=idle t p.
  Proof.
    intros K L F. destruct (enabled _ _ _ K L) as [_ E].
    unfold GuardMode.action,GuardMode.interrupt,GuardMode.ready. unfold GuardMode.in_phase in K.
    rewrite E,K,F,L. unfold GuardMode.live in L. apply andb_true_iff in L. rewrite (proj2 L).
    destruct t;try discriminate;try reflexivity.
    unfold idle. destruct (GuardMode.prepared p),(GuardMode.approved p);reflexivity.
  Qed.
  Lemma endpoint q u:
    GuardBus.reply (GuardRun.output q u)=GuardBus.pads (GuardRun.restore q) (GuardRun.read u) /\
    GuardBus.request (GuardRun.output q u)=GuardBus.command (GuardRun.restore q) (GuardRun.read u).
  Proof.
    rewrite GuardRun.visible. pose proof (GuardBus.realized (GuardRun.pins u q)) as K.
    cbv zeta in K. now rewrite GuardRun.regs,GuardRun.inputs in K.
  Qed.
  Theorem reset q u:
    GuardMode.cold (GuardRun.read u)=false ->
    clean (GuardRun.latch q u) Handoff.Idle /\
    GuardBus.reply (GuardRun.output q u)=GuardBus.reset /\ GuardBus.valid (GuardBus.request (GuardRun.output q u))=false.
  Proof.
    intro C. rewrite (proj1 (endpoint _ _)),(proj2 (endpoint _ _)).
    unfold clean,linked,GuardRun.sane. rewrite (GuardRun.reset q u C).
    split;[exact (conj GuardRange.empty (conj eq_refl eq_refl))|].
    cbn [GuardBus.command GuardBus.valid]. unfold GuardBus.pads.
    destruct (GuardMode.cold_reset (GuardRun.restore q) _ C) as [_ [A [_ E]]].
    rewrite A. now split.
  Qed.
  Theorem block q u s t:linked q t s -> ready u -> executing t=false ->
    clean (GuardRun.latch q u) (Handoff.next t (idle t (GuardRun.read u))) /\
    GuardBus.reply (GuardRun.output q u)=GuardBus.reset /\ GuardBus.valid (GuardBus.request (GuardRun.output q u))=false.
  Proof.
    intros [S [K _]] L E. destruct (GuardRun.feedback q u S) as [D V].
    destruct (enabled _ _ _ K L) as [A _]. rewrite E in A.
    pose proof (idle_action _ _ _ K L E) as I.
    pose proof (GuardMode.transition _ _ _ K (proj1 (proj1 (andb_true_iff _ _) L))) as T.
    rewrite I in T. rewrite (proj1 (endpoint _ _)),(proj2 (endpoint _ _)).
    split.
    - split;[exact V|]. rewrite D. split;[exact T|].
      cbn [GuardMode.tick GuardMode.packet]. unfold GuardMode.advance. rewrite A. reflexivity.
    - cbn [GuardBus.command GuardBus.valid]. unfold GuardBus.pads,GuardMode.issue. rewrite A. now split.
  Qed.
  Definition first t:=match t with
    | Handoff.Boot=>Handoff.Boot1 | Handoff.Start=>Handoff.Start1 | Handoff.Call=>Handoff.Call1 | _=>Handoff.Aborted end.
  Definition held q u:=GuardBus.reply (GuardRun.output q u)=GuardBus.reset /\
    GuardBus.valid (GuardBus.request (GuardRun.output q u))=false.
  Theorem gap t q u v:
    executing t=true -> clean q (first t) -> ready u -> ready v ->
    held q u /\ held (GuardRun.latch q u) v /\ clean (GuardRun.latch (GuardRun.latch q u) v) t.
  Proof.
    intros A D U V. destruct t;try discriminate.
    all: destruct (block q u _ _ D U eq_refl) as [E B];
      destruct (block _ v _ _ E V eq_refl) as [F C];
      exact (conj B (conj C F)).
  Qed.
  Theorem boot q r a u v : GuardMode.cold (GuardRun.read r)=false ->
    ready a -> ready u -> ready v ->
    let x:=GuardRun.latch q r in let y:=GuardRun.latch x a in
    held q r /\ held x a /\ held y u /\ held (GuardRun.latch y u) v /\
    clean (GuardRun.latch (GuardRun.latch y u) v) Handoff.Boot.
  Proof.
    intros C A U V x y.
    destruct (reset q r C) as [E B]. destruct (block _ _ _ _ E A eq_refl) as [D F].
    exact (conj B (conj F (gap Handoff.Boot y u v eq_refl D U V))).
  Qed.
  Definition choice (ok start:bool) :=
    if ok then if start then Handoff.Start1 else Handoff.Ready else Handoff.Aborted.
  Theorem prepare q u:clean q Handoff.Prepare -> ready u -> GuardMode.prepared (GuardRun.read u)=true ->
    held q u /\ clean (GuardRun.latch q u) (choice (GuardMode.approved (GuardRun.read u)) (GuardMode.start (GuardRun.read u))).
  Proof.
    intros D U A. destruct (block _ _ _ _ D U eq_refl) as [E B].
    split;[exact B|]. cbn [idle] in E. rewrite A in E.
    destruct (GuardMode.approved _),(GuardMode.start _);exact E.
  Qed.
  Theorem launch q u:clean q Handoff.Ready -> ready u -> GuardMode.launch (GuardRun.read u)=true ->
    held q u /\ clean (GuardRun.latch q u) Handoff.Call1.
  Proof.
    intros D U A. destruct (block _ _ _ _ D U eq_refl) as [E B].
    cbn [idle] in E. rewrite A in E. exact (conj B E).
  Qed.
  Definition action s tx f:=
    if GuardPort.interrupted s tx f then Handoff.Fault else
    if GuardPort.halted f then if PhysicalState.bit 6 f then Handoff.Trap else Handoff.Success else Handoff.Quiet.
  Lemma running b p t: GuardMode.in_phase b t -> GuardMode.live p=true -> executing t=true ->
    GuardMode.action b p=action (GuardMode.packet b) (GuardMode.tx p) (GuardMode.flags p).
  Proof.
    intros D L A. pose proof (proj2 (enabled _ _ _ D L)) as E. rewrite A in E.
    unfold GuardMode.action,GuardMode.interrupt,GuardMode.ready. rewrite E,L. unfold GuardMode.live in L.
    rewrite (proj2 (proj1 (andb_true_iff _ _) L)). unfold GuardMode.in_phase in D.
    rewrite D. destruct t;try discriminate;reflexivity.
  Qed.
  Theorem edge q u t s:linked q t s -> ready u -> executing t=true ->
    let k:=Handoff.private t in let p:=GuardRun.read u in let x:=GuardMode.tx p in let f:=GuardMode.flags p in
    let w:=GuardMode.record_port p in
    linked (GuardRun.latch q u) (Handoff.next t (action s x f)) (GuardPort.next true k s x f w) /\
    GuardBus.reply (GuardRun.output q u)=Cycle.pads (GuardPort.receive true k s x f w) (GuardPort.control true k s x f w) /\
    GuardBus.request (GuardRun.output q u)=GuardBus.Offer (GuardPort.request true k s x f) (GuardPort.header s)
      (GuardPort.fetching s) (GuardPort.addr s) (GuardPort.data s x).
  Proof.
    intros [S [K J]] L E. cbv zeta.
    destruct (GuardRun.feedback q u S) as [D V].
    pose proof (proj1 (enabled _ _ _ K L)) as A. rewrite E in A.
    pose proof (proj2 (GuardMode.publication _ _ _ K L)) as W.
    pose proof (GuardMode.transition _ _ _ K (proj1 (proj1 (andb_true_iff _ _) L))) as T.
    rewrite (running _ _ _ K L E),J in T.
    split.
    - split;[exact V|]. rewrite D. split;[exact T|].
      cbn [GuardMode.tick GuardMode.packet]. unfold GuardMode.advance. now rewrite A,W,J.
    - rewrite (proj1 (endpoint _ _)),(proj2 (endpoint _ _)).
      unfold GuardBus.command,GuardBus.pads,GuardMode.receive,GuardMode.handshake,GuardMode.issue. rewrite A,W,J. now split.
  Qed.
  Definition exit x:=if x=?0 then Handoff.Success else Handoff.Trap.
  Definition finished t:=match t with Handoff.Call=>true|_=>false end.
  Lemma retire q u t s:linked q t s -> ready u -> executing t=true ->
    let x:=GuardMode.tx (GuardRun.read u) in let f:=GuardMode.flags (GuardRun.read u) in
    GuardPort.interrupted s x f=false -> GuardPort.halted f=true ->
    let v:=GuardRun.latch q u in
    clean v (Handoff.next t (exit x)) /\ GuardMode.status (GuardRun.restore v)=x /\
    GuardMode.completed (GuardRun.restore v)=finished t.
  Proof.
    intros D L E x f I A v.
    pose proof (proj1 (edge _ _ _ _ D L E)) as J.
    fold x f v in J. unfold action,GuardPort.next in J.
    assert (T:PhysicalState.bit 6 f=negb (x=?0)).
    { unfold GuardPort.interrupted in I. rewrite A in I. apply orb_false_iff in I.
      destruct (PhysicalState.bit 6 f),(x=?0);cbn in I;intuition discriminate. }
    rewrite I,A,T,orb_true_r in J.
    split;[unfold exit;destruct (x=?0);exact J|].
    destruct D as [S [K W]]. unfold v. rewrite (proj1 (GuardRun.feedback _ _ S)).
    pose proof (proj1 (enabled _ _ _ K L)) as U. rewrite E in U.
    cbn [GuardMode.tick GuardMode.status GuardMode.completed]. unfold GuardMode.report,GuardMode.latched,GuardMode.interrupt,GuardMode.halt.
    rewrite (running _ _ _ K L E),W,U. unfold action.
    rewrite (proj1 (proj1 (andb_true_iff _ _) L)). fold x f. rewrite I,A,T,andb_false_r.
    unfold GuardMode.in_phase in K. rewrite K.
    destruct t;try discriminate;destruct (x=?0);now split.
  Qed.
End GuardPhase.
