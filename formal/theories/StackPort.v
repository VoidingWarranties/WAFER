(* SPDX-License-Identifier: Apache-2.0 *)
(* Every stack cell is eight bytes wide. Narrow Wasm results have their
   upper half zeroed by the instruction forming the value. *)
From Sable Require Export Machine MemoryStep.
From Coq Require Import List NArith ZArith Lia Bool.
Import ListNotations Mirror PhysicalState Peripheral Machine.
Module StackPort.
  Local Open Scope N_scope.
  Local Opaque Clock.next step.
  Definition slot a := Command 2 a 8 false.
  Definition added snap a v := Snapshot.put snap 2 a v.
  Definition result s := WritePacket.finish (step s).
  Lemma memory snap m a v : Linear.represents snap m ->
    Linear.represents (added snap a v) m.
  Proof.
    intros [[O L G] M C A]. constructor;[constructor| | |];assumption.
  Qed.
  Lemma read_back code snap a v :
    Snapshot.fetch code (added snap a v) (slot a) = Some v.
  Proof. apply Snapshot.written. Qed.
  Lemma launch s v :
    LoadWord.pushes s pins v ->
    launched (step s) 242 (s SP) Fetch /\ step s Data=v /\ step s SP=s SP+1.
  Proof.
    intros [S [A [H [R [D P]]]]]. unfold launched. now rewrite !read_step by reflexivity.
  Qed.
  Lemma push code mut snap s (ph:phase) v :
    ordinary s -> s State=number ph -> number ph <> number Issue ->
    Cycle.bus (number ph)=false -> number ph <> number Halt ->
    s SP<65535 -> LoadWord.pushes s pins v ->
    Path.moves (Snapshot.closed code mut) snap Idle s 14 [Write (slot (s SP)) v]
      (added snap (s SP) v) Idle (result s) /\
    ordinary (result s) /\ result s State=number Fetch /\ result s SP=s SP+1.
  Proof.
    intros O S I B H L X. destruct (launch _ _ X) as [Q [D P]].
    pose proof (normal _ O ltac:(now rewrite S)) as N.
    assert (A:v=step s Data mod Octets.radix (size (slot (s SP)))).
    { rewrite <-D. symmetry. apply N.mod_small. exact (bound _ (proj1 N) Data). }
    assert (C:write (Snapshot.closed code mut) snap (slot (s SP)) v=
          Some (added snap (s SP) v)).
    { change ((if s SP <? 65535 then Some (added snap (s SP) v) else None) =
              Some (added snap (s SP) v)). now rewrite (proj2 (N.ltb_lt _ _) L). }
    destruct (sending _ _ _ _ _ N Q eq_refl _ _ _ _ eq_refl eq_refl A C) as [G [T F]].
    split;[exact (Path.compose (pulse _ _ _ _ S B H) G)|]. split;[exact T|split;assumption].
  Qed.

  Definition loaded s v := ReadPacket.finish (step s) v.
  Definition on_stack snap a v := Snapshot.get snap 2 a=Some v /\ v<2^64.
  Lemma pull code mut snap s (ph r:phase) a v :
    ordinary s -> s State=number ph -> number ph <> number Issue ->
    Cycle.bus (number ph)=false -> number ph <> number Halt ->
    launched (step s) 114 a r -> on_stack snap a v ->
    let z:=loaded s v in
    Path.moves (Snapshot.closed code mut) snap Idle s 14 [Read (slot a) v] snap Idle z /\
    ordinary z /\ z State=number r /\ z Data=v.
  Proof.
    intros O S I B H Q [V F] z.
    pose proof (normal _ O ltac:(now rewrite S)) as N.
    assert (C:read (Snapshot.closed code mut) snap (slot a)=Some (snap,v)).
    { change (option_map (fun x=>(snap,x)) (Snapshot.get snap 2 a)=Some (snap,v)). now rewrite V. }
    destruct (receiving _ _ _ _ _ N Q eq_refl _ _ _ _ eq_refl eq_refl C F) as [G T].
    exact (conj (Path.compose (pulse _ _ _ _ S B H) G) T).
  Qed.
  Lemma last a v snap :
    v<2^64 -> on_stack (added snap a v) a v.
  Proof. intros L. split;[apply Snapshot.written|exact L]. Qed.
  Lemma preserve a b v w snap :
    b<>a -> on_stack snap b w -> on_stack (added snap a v) b w.
  Proof.
    intros D [V L]. split;[|exact L]. unfold added.
    now rewrite Snapshot.distinct by (right;congruence).
  Qed.
End StackPort.
