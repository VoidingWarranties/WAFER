(* SPDX-License-Identifier: Apache-2.0 *)
(* Instruction-boundary simulation from the original encoding, through
   every physical clock, to a WasmCert reduction and another boundary.
   Out-of-bounds accesses preserve the original snapshot. *)
From WAFER Require Export MemoryEntry.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror PhysicalState Peripheral Machine Retire.
Module MemoryInstruction.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module E:=MemoryEntry.
  Lemma fixed_write s : ordinary s -> s State=number Access -> fixed s (StackPort.result s).
  Proof.
    intros O S. apply (trans _ (step s));[frame O S|apply Retire.write].
  Qed.
  Lemma fixed_read s w :
    ordinary s -> s State=number Access ->
    ordinary (StackPort.loaded s w) -> StackPort.loaded s w State=number Load ->
    fixed s (StackPort.result (StackPort.loaded s w)).
  Proof.
    intros O S T H. apply (trans _ (StackPort.loaded s w)).
    - apply (trans _ (step s));[frame O S|apply Retire.read].
    - apply (trans _ (step (StackPort.loaded s w)));[frame T H|apply Retire.write].
  Qed.
  Lemma reject rom mut snap s n t :
    path rom mut snap s n snap t -> MemoryRun.fault (Snapshot.closed rom mut) snap t ->
    trapped rom mut snap s (n+1) 5.
  Proof.
    intros P [A [S T]]. exists (step t). split;[|now split].
    exact (join _ _ _ _ _ _ _ _ _ _ P (omit _ _ _ _ _ _ _ _ A)).
  Qed.
  Section Abstract.
    Context {hf:eqtype.Equality.type} (h:host hf)
      (hs:eqtype.Equality.sort (host_state h))
      (st:store_record (eqtype.Equality.sort hf)) (f:frame) (i:nat)
      (m:memory) (snap:Snapshot.store) (rom mut:list N).
    Hypotheses (index:@smem_ind hf st (f_inst f) = Some i)
               (entry:nth_error (s_mems st) i = Some m)
               (image:Linear.represents snap m).
    Theorem load s a d base vs k l al off :
      at_pc rom snap s a base (VAL_int32 k::vs) ->
      s Pages=Snapshot.pages snap -> E.encoded a (Payload.opcode l) al off d ->
      let code:=MemoryStep.load_code k l al off in
      if Snapshot.memory_ok snap (MemoryPort.target k+off) (Payload.bytes l) then
        exists v snap' t, typeof v=Payload.ty l /\
          MemoryStep.step h hs st f code st [MemoryStep.const v] /\
          successful rom mut snap s base (v::vs) (E.cost a d+14+28) snap' t d /\
          Linear.represents snap' m /\ t Pages=Snapshot.pages snap'
      else MemoryStep.step h hs st f code st [AI_trap] /\
           trapped rom mut snap s (E.cost a d+14+1) 5.
    Proof.
      intros R M C code.
      destruct (E.loading rom mut snap s a d l al off k base vs R M C)
        as [u [[P [[O A D G] [H V]]] F]].
      pose proof (MemoryRun.reading_run h hs st f i m snap rom mut index entry image
         u k l al off (proj1 O) A F) as T. cbv zeta in T.
      destruct (Snapshot.memory_ok _ _ _).
      - destruct T as [v [w [t [snap' [Tv [J [Q [N [S [SP0 [I [L [Z [B W]]]]]]]]]]]]]].
        assert (K:fixed u t).
        { rewrite Z. exact (fixed_read u w O (MemoryPort.state _ _ _ _ _ _ A) B W). }
        pose proof (Pop.trans _ _ _ G (proj1 K)) as Y0.
        exists v,snap',t. split;[exact Tv|]. split;[exact J|]. split.
        + split;[exact (join _ _ _ _ _ _ _ _ _ _ P (omit _ _ _ _ _ _ _ _ Q))|].
          split.
          * constructor.
            -- exact (ready _ _ _ _ _ (position _ _ _ _ _ _ R) Y0 N S (located _ _ _ _ D K)).
            -- cbn [length]. rewrite Nat2N.inj_succ. lia.
            -- rewrite SP0,I. now apply Operands.pushed.
          * split;[exact Y0|]. rewrite I. intros r j X U. apply Operands.put;[exact X|lia].
        + split;[exact L|]. destruct Y0 as [_ [_ [_ [U _]]]].
          rewrite U,M,I. reflexivity.
      - destruct T as [J B]. exact (conj J (reject _ _ _ _ _ _ P B)).
    Qed.

    Theorem store s a d base vs k op al off v :
      at_pc rom snap s a base (v::VAL_int32 k::vs) ->
      typeof v=MemoryPort.kind op -> s Pages=Snapshot.pages snap ->
      E.encoded a (MemoryPort.code op) al off d ->
      let code:=MemoryStep.store_code k v op al off in
      let addr:=MemoryPort.target k+off in let n:=MemoryPort.count op in
      if Snapshot.memory_ok snap addr n then
        exists m' snap' t,
          MemoryStep.step h hs st f code (MemoryStep.replace_mem st i m') [] /\
          successful rom mut snap s base vs (E.cost a d+28+(6+n)) snap' t d /\
          Linear.represents snap' m' /\ t Pages=Snapshot.pages snap' /\
          snap'=Snapshot.scatter snap addr n (Linear.raw v)
      else MemoryStep.step h hs st f code st [AI_trap] /\
           trapped rom mut snap s (E.cost a d+28+1) 5.
    Proof.
      intros R X M C code addr n.
      destruct (E.storing rom mut snap s a d op al off k v base vs R M C)
        as [u [[P [[O A D G] [H V]]] F]].
      pose proof (MemoryRun.writing_run h hs st f i m snap rom mut index entry image
         u k op al off v (proj1 O) A X F) as T. cbv zeta in T. fold addr n in T.
      destruct (Snapshot.memory_ok _ _ _).
      - destruct T as [m' [snap' [t [J [Q [N [S [SP0 [L [I Z]]]]]]]]]].
        assert (K:fixed u t).
        { rewrite Z. exact (fixed_write u O (MemoryPort.state _ _ _ _ _ _ A)). }
        pose proof (Pop.trans _ _ _ G (proj1 K)) as Y0.
        exists m',snap',t. split;[exact J|]. split.
        + split;[exact (join _ _ _ _ _ _ _ _ _ _ P (omit _ _ _ _ _ _ _ _ Q))|].
          split.
          * constructor.
            -- exact (ready _ _ _ _ _ (position _ _ _ _ _ _ R) Y0 N S (located _ _ _ _ D K)).
            -- now rewrite SP0.
            -- rewrite SP0,I. apply (Operands.keep _ _ _ _ V). apply Operands.memory.
          * split;[exact Y0|]. rewrite I. apply Operands.memory.
        + split;[exact L|]. split;[|exact I]. destruct Y0 as [_ [_ [_ [U _]]]].
          rewrite U,M,I. unfold Snapshot.pages,Snapshot.page_info,Snapshot.data.
          now rewrite Snapshot.untouched by (left;discriminate).
      - destruct T as [J B]. exact (conj J (reject _ _ _ _ _ _ P B)).
    Qed.
  End Abstract.
End MemoryInstruction.
