(* SPDX-License-Identifier: Apache-2.0 *)
(* Architectural state at successive instruction boundaries. The file
   may still contain scratch data and the last transfer's address. *)
From WAFER Require Export Operands.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine.
Module Retire.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition fixed (s t:file) := Pop.context s t /\ t PC=s PC.
  Definition important r :=
    match r with CP|FP|BP|Pages|MaxPages|PC => true | _=>false end.
  Lemma trans s t u : fixed s t -> fixed t u -> fixed s u.
  Proof.
    intros [A C] [B D]. split;[exact (Pop.trans _ _ _ A B)|now rewrite D].
  Qed.
  Lemma unchanged s t : (forall r, important r=true -> t r=s r) -> fixed s t.
  Proof. intro E. unfold fixed,Pop.context. repeat split;apply E;reflexivity. Qed.
  Lemma read s v : fixed (step s) (StackPort.loaded s v).
  Proof. apply unchanged;intros r R;destruct r;try discriminate;reflexivity. Qed.
  Lemma write s : fixed (step s) (StackPort.result s).
  Proof. apply unchanged;intros r R;destruct r;try discriminate;reflexivity. Qed.
  Lemma protected s (ph:phase) :
    ordinary s -> s State=number ph -> number ph<>number Issue ->
    Cycle.bus (number ph)=false ->
    (forall r, important r=true -> original (Cycle.controller (number ph)) r=None) ->
    fixed s (step s).
  Proof.
    intros O S I B K. apply unchanged. intros r R.
    apply (keep _ _ _ O S I B);[destruct r;try discriminate;reflexivity|
      intro X;subst;discriminate|now apply K].
  Qed.
  Ltac frame O S :=
    apply (protected _ _ O S);try discriminate;[reflexivity|
      let r:=fresh "r" in let R:=fresh "important" in
        intros r R;destruct r;try discriminate;reflexivity].
  Lemma located rom s t b : CodePort.located rom s b -> fixed s t -> CodePort.located rom t b.
  Proof. intros [U L] [_ E]. split;[exact U|now rewrite E]. Qed.
  Lemma ready rom s a t b :
    Prefix.ready rom s a -> Pop.context s t ->
    ordinary t -> t State=number Fetch -> CodePort.located rom t b ->
    Prefix.ready rom t b.
  Proof.
    intros P [E _] O S C. constructor;[exact O|exact S|rewrite E;exact (Prefix.running _ _ _ P)|exact C].
  Qed.
  Definition path rom mut snap s n snap' t :=
    exists es, Path.moves (Snapshot.closed rom mut) snap Idle s n es snap' Idle t.
  Record at_pc rom snap s a base vs : Prop := {
    position: Prefix.ready rom s a;
    height: s SP = base+N.of_nat (length vs);
    slots: Operands.stack snap (s SP) vs
  }.

  Lemma omit rom mut snap s n es snap' t :
    Path.moves (Snapshot.closed rom mut) snap Idle s n es snap' Idle t ->
    path rom mut snap s n snap' t.
  Proof. intro A. now exists es. Qed.
  Lemma join rom mut snap s n snap' t n' snap'' u :
    path rom mut snap s n snap' t -> path rom mut snap' t n' snap'' u ->
    path rom mut snap s (n+n') snap'' u.
  Proof.
    intros [es E] [fs F]. exact (omit _ _ _ _ _ _ _ _ (Path.compose E F)).
  Qed.
  Lemma duration rom mut snap s n snap' t k :
    path rom mut snap s n snap' t -> n=k -> path rom mut snap s k snap' t.
  Proof. now intros T <-. Qed.
  Definition trapped rom mut snap s n status :=
    exists t, path rom mut snap s n snap t /\ t State=number Halt /\ t Status=status.
  Lemma trap rom mut snap s n u status :
    path rom mut snap s n snap u -> u State=number Halt -> u Status=status ->
    trapped rom mut snap s n status.
  Proof. intros. now exists u. Qed.
  Definition successful rom mut snap s base vs n snap' t b :=
    path rom mut snap s n snap' t /\ at_pc rom snap' t b base vs /\ Pop.context s t /\
    Operands.intact snap snap' base.
End Retire.
