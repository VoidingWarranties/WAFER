(* SPDX-License-Identifier: Apache-2.0 *)
(* Non-code objects, addressed in slots. Values and control records
   are 64 bits. Only signature IDs have a 32-bit payload. *)
From WAFER Require Export StackPut.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Retire.
Module ObjectPort.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition sparse k := match k with Code|Mem|Host=>false|_=>true end.
  Definition width k := match k with Types=>4%nat | _=>8%nat end.
  Definition header k := match k with Types=>55|_=>112+number k end.
  Definition cmd k a := Command (number k) a (width k) false.
  Definition entry snap k a v := Snapshot.get snap (number k) (Snapshot.location snap (number k) a)=Some v /\
    v<Octets.radix (width k).
  Lemma receive rom mut snap k a v p t :
    sparse k=true -> entry snap k a v ->
    ordinary t -> launched t (header k) a p ->
    let z:=ReadPacket.finish t v in
    path rom mut snap t 13 snap z /\ ordinary z /\ z State=number p /\ z Data=v.
  Proof.
    intros K [V L] O Q z.
    assert (E:Peripheral.read (Snapshot.closed rom mut) snap (cmd k a)=Some (snap,v)).
    { replace (Peripheral.read (Snapshot.closed rom mut) snap (cmd k a)) with
        (option_map (fun x=>(snap,x)) (Snapshot.get snap (number k) (Snapshot.location snap (number k) a)))
        by (destruct k;try discriminate;reflexivity).
      now rewrite V. }
    destruct (receiving _ _ _ _ _ O Q ltac:(destruct k;try discriminate;reflexivity)
      _ _ _ (cmd k a) ltac:(destruct k;try discriminate;reflexivity)
      ltac:(destruct k;try discriminate;reflexivity) E L) as [A B0].
    split;[exact (omit _ _ _ _ _ _ _ _ A)|exact B0].
  Qed.
  Definition free (ph:phase) := number ph<>number Issue /\
    Cycle.bus (number ph)=false /\ number ph<>number Halt.
  Lemma read rom mut snap s ph k a v p :
    ordinary s -> s State=number ph -> free ph ->
    sparse k=true -> entry snap k a v -> launched (step s) (header k) a p ->
    let z:=StackPort.loaded s v in
    path rom mut snap s 14 snap z /\ ordinary z /\ z State=number p /\ z Data=v.
  Proof.
    intros O S [I [G H]] K V Q z.
    destruct (receive rom mut snap k a v p _ K V (normal s O ltac:(now rewrite S)) Q) as [A R].
    split;[exact (join _ _ _ _ _ _ _ _ _ _ (omit _ _ _ _ _ _ _ _ (pulse _ _ _ _ S G H)) A)|exact R].
  Qed.
  Definition allowed mut k a :=
    match k with
    | Values=>a<65535
    | Control=>a<32767
    | Globals=>In a mut
    | _=>False end.
  Definition written snap (k:space) a v :=
    Snapshot.put snap (number k) (Snapshot.location snap (number k) a) v.
  Lemma write rom mut snap s ph k a v (p:phase) :
    ordinary s -> s State=number ph -> free ph ->
    allowed mut k a -> launched (step s) (128+header k) a p -> step s Data=v ->
    let z:=StackPort.result s in
    path rom mut snap s 14 (written snap k a v) z /\ ordinary z /\ z State=number p.
  Proof.
    intros O S [I [G H]] K Q D z.
    assert (X:width k=8%nat) by (destruct k;try contradiction;reflexivity).
    assert (E:Peripheral.write (Snapshot.closed rom mut) snap (cmd k a) v=
        Some (written snap k a v)).
    { destruct k;try contradiction.
      - change ((if a <? 65535 then Some (written snap Values a v) else None)=
          Some (written snap Values a v)). now rewrite (proj2 (N.ltb_lt _ _) K).
      - change ((if a <? 32767 then Some (written snap Control a v) else None)=
          Some (written snap Control a v)). now rewrite (proj2 (N.ltb_lt _ _) K).
      - change ((if existsb (N.eqb a) mut then Some (written snap Globals a v) else None)=
          Some (written snap Globals a v)).
        assert (Y0:existsb (N.eqb a) mut=true) by
          (apply existsb_exists;exists a;split;[exact K|apply N.eqb_refl]).
        now rewrite Y0. }
    pose proof (normal _ O ltac:(now rewrite S)) as J.
    assert (L:v=step s Data mod Octets.radix (size (cmd k a))).
    { cbn [size cmd]. rewrite X,<-D. symmetry. apply N.mod_small. exact (bound _ (proj1 J) Data). }
    destruct (sending _ _ _ _ _ J Q ltac:(destruct k;try contradiction;reflexivity)
      _ _ _ (cmd k a) ltac:(destruct k;try contradiction;reflexivity)
      ltac:(destruct k;try contradiction;reflexivity) L E) as [A R].
    cbn [size cmd] in A. rewrite X in A.
    split;[exact (omit _ _ _ _ _ _ _ _ (Path.compose (pulse _ _ _ _ S G H) A))|exact R].
  Qed.

  Definition row (s t:file) := forall r,observation r=false -> r<>Done -> step s r=t r.
  Lemma phase s ph :
    ordinary s -> s State=number ph -> free ph ->
    row s (execute (Cycle.controller (number ph)) s pins).
  Proof. intros O S [I [B H]] r R D. exact (op _ _ _ (proj2 O) S I B R D). Qed.
  Lemma dispatch s x :
    ordinary s -> s State=number States.Dispatch -> s Op=x ->
    row s (execute (Dispatch.target x) s pins).
  Proof. intros O S K r R D. exact (Dispatch.select _ _ _ O S K R D). Qed.
  Lemma single rom mut snap s ph :
    ordinary s -> s State=number ph -> free ph ->
    path rom mut snap s 1 snap (step s) /\ ordinary (step s).
  Proof.
    intros O S [I [G H]]. split;[exact (omit _ _ _ _ _ _ _ _ (pulse _ _ _ _ S G H))|].
    apply normal;[exact O|now rewrite S].
  Qed.
  Ltac free_state := unfold free;repeat split;discriminate.
  Ltac fields E := repeat split;rewrite E by (try discriminate;reflexivity);try reflexivity.
  Ltac fixed_row E := apply Retire.unchanged;intros r L;destruct r;try discriminate;
    rewrite E by (try discriminate;reflexivity);reflexivity.
End ObjectPort.
