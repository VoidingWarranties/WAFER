(* SPDX-License-Identifier: Apache-2.0 *)
(* A byte cursor represents a suffix of the immutable original module.
   A physical access to this cursor has no side effects on the store. *)
From Sable Require Export Machine Reader.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine.
Module CodePort.
  Local Open Scope N_scope.
  Record valid (rom:list N) (c:Reader.cursor) : Prop := {
    size_ok : N.of_nat (length rom)<2^32;
    limit : Reader.pc c<=N.of_nat (length rom);
    suffix : skipn (N.to_nat (Reader.pc c)) rom=Reader.rest c
  }.
  Definition line pc opcode := Command 1 pc 1 opcode.
  Definition event pc opcode x := Read (line pc opcode) x.
  Lemma advance rom a x b :
    valid rom a -> Reader.byte a=Some (x,b) ->
    x<256 /\ valid rom b /\ Reader.pc b=Reader.pc a+1 /\ Reader.pc b<2^32 /\
    Snapshot.code_at rom (Reader.pc a) 1=Some x.
  Proof.
    intros [L U E] R. destruct a as [pc [|z zs]];[discriminate|].
    cbn [Reader.byte Reader.pc Reader.rest] in *. destruct (z <? 256) eqn:Z;[|discriminate].
    inversion R;subst. apply N.ltb_lt in Z. split;[assumption|].
    assert (V:pc<N.of_nat (length rom)).
    { apply (f_equal (@length N)) in E. rewrite skipn_length in E. cbn [length] in E. lia. }
    cbn [Reader.pc]. split.
    - constructor;[exact L|cbn [Reader.pc];lia|].
      cbn [Reader.pc Reader.rest]. rewrite N2Nat.inj_succ.
      change (skipn (1+N.to_nat pc) rom=zs).
      rewrite <-skipn_skipn,E. reflexivity.
    - split;[now rewrite N.add_1_r|]. split;[lia|].
      unfold Snapshot.code_at. change (N.of_nat 1) with 1. rewrite (proj2 (N.leb_le (pc+1) (N.of_nat (length rom))) ltac:(lia)),E.
      change (Some (x+0)=Some x). now rewrite N.add_0_r.
  Qed.
  Definition located rom s c := valid rom c /\ s PC=Reader.pc c.
  Definition loaded s v := ReadPacket.finish (step s) v.
  Definition next (s:file) := clip 32 (s PC+1).
  Definition asks s (r:phase) :=
    launched (step s) 1 (s PC) r /\ step s PC=next s.

  Definition fetched (r:phase) := number r =? number Decode.
  Lemma at_byte rom mut snap s (ph r:phase) a x b :
    ordinary s -> s State=number ph -> number ph<>number Issue ->
    Cycle.bus (number ph)=false -> number ph<>number Halt ->
    located rom s a -> Reader.byte a=Some (x,b) -> asks s r ->
    let z:=loaded s x in
    Path.moves (Snapshot.closed rom mut) snap Idle s 14
      [event (Reader.pc a) (fetched r) x] snap Idle z /\
    ordinary z /\ z State=number r /\ z Data=x /\ located rom z b.
  Proof.
    intros O S I B H [U P] D [L A] z.
    pose proof (normal _ O ltac:(now rewrite S)) as T.
    destruct (advance _ _ _ _ U D) as [V [W [Q [K X]]]].
    assert (R:read (Snapshot.closed rom mut) snap (line (Reader.pc a) (fetched r))=Some (snap,x)).
    { change (option_map (fun v=>(snap,v)) (Snapshot.code_at rom (Reader.pc a) 1)=Some (snap,x)).
      now rewrite X. }
    assert (F:suitable 1 r=true).
    { unfold suitable. rewrite (orb_true_r _). reflexivity. }
    assert (E:query 1 (s PC) r = line (Reader.pc a) (fetched r)) by now rewrite P.
    destruct (receiving _ _ _ _ _ T L F _ _ _ _ eq_refl E R V) as [G [N [J Y]]].
    split;[exact (Path.compose (pulse _ _ _ _ S B H) G)|]. split;[exact N|].
    split;[exact J|]. split;[exact Y|]. split;[exact W|].
    change (step s PC=Reader.pc b). rewrite A. unfold next.
    rewrite P,<-Q. apply N.mod_small. exact K.
  Qed.
  Definition core r :=
    match r with SP|CP|FP|BP|Pages|MaxPages => true | _=>false end.
  Definition context (s t:file) := forall r, core r=true -> t r=s r.
  Lemma refl s : context s s.
  Proof. intros r R. reflexivity. Qed.
  Lemma trans s t u : context s t -> context t u -> context s u.
  Proof. intros F G r R. now rewrite (G _ R),(F _ R). Qed.

  Lemma context_step s (ph:phase) :
    ordinary s -> s State=number ph -> number ph<>number Issue ->
    Cycle.bus (number ph)=false ->
    (forall r, core r=true -> original (Cycle.controller (number ph)) r=None) ->
    context s (step s).
  Proof.
    intros O S I B F r R. apply (keep _ _ _ O S I B);
      [destruct r;try discriminate;reflexivity|intro X;subst;discriminate|now apply F].
  Qed.
  Lemma context_byte s v :
    context s (step s) -> context s (loaded s v).
  Proof.
    intros C r R. rewrite <-(C _ R). destruct r;try discriminate;reflexivity.
  Qed.
  Lemma byte_read s (ph r:phase) :
    Cycle.normal s -> s State=number ph -> number ph<>number Issue ->
    Cycle.bus (number ph)=false ->
    (forall i, Cycle.engine s pins i = execute (Logic.Bus.read_byte r) s pins i) ->
    asks s r.
  Proof.
    intros N S I B F. assert (Q:s State<>17) by (rewrite S;exact I).
    unfold asks,launched. repeat split; rewrite read_step by reflexivity;
      rewrite (Cycle.run_idle s pins _ N Q eq_refl),F by reflexivity; try reflexivity.
    change (clip 7 (number r) = number r). destruct r;reflexivity.
  Qed.
  Lemma fetch s : Cycle.normal s -> s State=number Fetch -> s CP<>0 -> asks s Decode.
  Proof.
    intros N S L. apply (byte_read s Fetch Decode N S ltac:(discriminate) eq_refl).
    intro i. rewrite Cycle.engine_case,S.
    change (run (either (Logic.is Logic.Bus.cp 0) (Logic.Bus.trap 0)
              (Logic.Bus.read_byte Decode)) s pins i (s i)=
            execute (Logic.Bus.read_byte Decode) s pins i).
    rewrite Cycle.if_run. change (truth (compute (Logic.is Logic.Bus.cp 0) s pins))
      with (truth (flag (s CP =? 0))). now rewrite truth_flag,(proj2 (N.eqb_neq _ _) L).
  Qed.
  Theorem instruction rom mut snap s a x b :
    ordinary s -> s State=number Fetch -> s CP<>0 ->
    located rom s a -> Reader.byte a=Some (x,b) ->
    let z:=loaded s x in
    Path.moves (Snapshot.closed rom mut) snap Idle s 14
      [event (Reader.pc a) true x] snap Idle z /\
    ordinary z /\ z State=number Decode /\ z Data=x /\ located rom z b /\ context s z.
  Proof.
    intros O S L C D z.
    destruct (at_byte rom mut snap s Fetch Decode a x b O S ltac:(discriminate)
      eq_refl ltac:(discriminate) C D (fetch s (proj2 O) S L)) as [P [T [H [V G]]]].
    split;[exact P|]. split;[exact T|]. split;[exact H|]. split;[exact V|].
    split;[exact G|]. apply context_byte. apply (context_step s Fetch O S);try discriminate;
      [reflexivity|intros r R;destruct r;try discriminate;reflexivity].
  Qed.
End CodePort.
