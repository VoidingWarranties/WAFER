(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export Operands.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine.
Module MemoryOperands.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition q:=mux Logic.MemoryUnit.store (Logic.encoded StoreData) (Logic.encoded Access).
  Definition dest (s:file) := if s Op <? 54 then Access else StoreData.
  Definition save (s:file) r := if reg_eq_dec Y r then s Data else s r.
  Lemma selected s : compute q s pins=number (dest s).
  Proof.
    change ((if truth (flag (negb (s Op <? 54))) then number StoreData else number Access)=
             number (dest s)). unfold dest. rewrite truth_flag. now destruct (s Op <? 54).
  Qed.
  Lemma first s rom mut snap v tail :
    ordinary s -> s State=number LoadAddr ->
    Operands.stack snap (s SP) (v::tail) ->
    let t:=StackPort.loaded s (Linear.raw v) in
    Path.moves (Snapshot.closed rom mut) snap Idle s 14
      [Pop.event (Pop.top s) (Linear.raw v)] snap Idle t /\
    ordinary t /\ t State=number (dest s) /\ t SP=Pop.top s /\ t Data=Linear.raw v /\
    Pop.context s t /\ t Op=s Op /\ t PC=s PC /\ t Aux=s Aux /\
    Operands.stack snap (t SP) tail /\ t SP<65535.
  Proof.
    intros O S A t. destruct (Operands.popped _ _ _ _ A) as [L [J K]].
    assert (D:Pop.prior s q s).
    { intro r. rewrite Cycle.engine_case,S. reflexivity. }
    destruct (Pop.consume rom mut snap s LoadAddr _ _ _ _ O S ltac:(discriminate)
      eq_refl ltac:(discriminate) D (selected s) L J) as [T [N [H [P [V W]]]]].
    split;[exact T|]. split;[exact N|]. split;[exact H|]. split;[exact P|]. split;[exact V|].
    split;[unfold Pop.context;repeat split;apply W;reflexivity|].
    split;[apply W;reflexivity|]. split;[apply W;reflexivity|]. split;[apply W;reflexivity|].
    pose proof (bound _ (proj1 O) SP) as B. change (s SP<65536) in B.
    change (t SP=Pop.top s) in P. rewrite P. unfold Pop.top. split;[exact K|lia].
  Qed.

  Lemma store s rom mut snap v k tail :
    ordinary s -> s State=number LoadAddr -> 54<=s Op ->
    Operands.stack snap (s SP) (v::VAL_int32 k::tail) ->
    exists t,
    Path.moves (Snapshot.closed rom mut) snap Idle s 28
      [Pop.event (Pop.top s) (Linear.raw v);
       Pop.event (Pop.top s-1) (Linear.raw (VAL_int32 k))] snap Idle t /\
    ordinary t /\ t State=number Access /\ t SP=Pop.top s-1 /\
    t Data=Linear.raw (VAL_int32 k) /\ t Y=Linear.raw v /\
    Pop.context s t /\ t Op=s Op /\ t PC=s PC /\ t Aux=s Aux /\
    Operands.stack snap (t SP) tail.
  Proof.
    intros O S B A.
    destruct (first _ rom mut _ _ _ O S A) as [T [N [H [P [V [C [X [R [U [E F]]]]]]]]]].
    set (z:=StackPort.loaded s (Linear.raw v)) in *.
    unfold dest in H. rewrite (proj2 (N.ltb_ge _ _) B) in H.
    destruct (Operands.popped _ _ _ _ E) as [L [J K]].
    assert (D:Pop.prior z (Logic.encoded Access) (save z)).
    { intro r. rewrite Cycle.engine_case,H. reflexivity. }
    destruct (Pop.consume rom mut snap z StoreData Access _ _ _ N H ltac:(discriminate)
      eq_refl ltac:(discriminate) D eq_refl L J) as [T1 [N1 [H1 [P1 [V1 W]]]]].
    set (t:=StackPort.loaded z (Linear.raw (VAL_int32 k))) in *.
    assert (Q:Pop.top z=Pop.top s-1) by (unfold Pop.top at 1;now rewrite P).
    rewrite Q in T1. exists t. split;[exact (Path.compose T T1)|]. split;[exact N1|].
    split;[exact H1|]. split;[now rewrite P1|]. split;[exact V1|].
    split;[rewrite (W Y eq_refl);exact V|]. split.
    - apply (Pop.trans _ z _ C). apply (Pop.lift _ _ _ W). unfold Pop.context. repeat split;reflexivity.
    - split;[rewrite (W Op eq_refl);exact X|]. split;[rewrite (W PC eq_refl);exact R|].
      split;[rewrite (W Aux eq_refl);exact U|]. rewrite P1. exact K.
  Qed.
  Lemma load_codes l :
    Dispatch.access (Payload.opcode l) /\ Payload.opcode l<54.
  Proof. unfold Dispatch.access. Payload.cases l;vm_compute;intuition discriminate. Qed.
  Lemma store_codes l :
    Dispatch.access (MemoryPort.code l) /\ 54<=MemoryPort.code l.
  Proof. unfold Dispatch.access. destruct l;vm_compute;intuition discriminate. Qed.
End MemoryOperands.
