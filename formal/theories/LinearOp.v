(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export Progress MemoryInstruction.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror PhysicalState Machine Retire World.
Module LinearOp.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module S:=StackTypes.
  Module E:=MemoryEntry.
  Module M:=MemoryPort.
  Definition load_op l al off := BI_load (Payload.ty l) (Payload.packed l) al off.
  Definition store_op w al off := BI_store (M.kind w) (M.pack w) al off.
  Lemma size_push u : u State=number Reserved -> u Data=0 -> u Op=63 ->
    StackPut.prior u (Logic.pad 47 (rd Pages)).
  Proof.
    intros S D X r. rewrite Cycle.engine_case,S.
    change (execute Logic.DecodeUnit.reserved u pins r =
      execute (Logic.Bus.push (Logic.pad 47 (rd Pages))) u pins r).
    unfold execute,Logic.DecodeUnit.reserved. rewrite !Cycle.if_run.
    change (Words.truth (compute (Logic.nonzero Logic.Bus.byte) u pins))
      with (Words.truth (Words.flag (negb (Words.field 0 8 (u Data) =? 0)))).
    change (Words.truth (compute (Logic.opcode 17) u pins)) with (Words.truth (Words.flag (u Op=?17))).
    change (Words.truth (compute (Logic.opcode 63) u pins)) with (Words.truth (Words.flag (u Op=?63))).
    now rewrite D,X.
  Qed.
  Section Host.
    Context {hf:eqtype.Equality.type} (h:host hf)
      (hs:eqtype.Equality.sort (host_state h)).
    Local Notation verifies := (Progress.verified h hs).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Lemma available p (st:store) m s f base :
      active p st m s f base -> tc_memory (declarations p)<>[] ->
      exists i ids mem, smem_ind (host_function:=hf) st (f_inst f)=Some i /\
        inst_memory (inst p)=i::ids /\ nth_error (s_mems st) i=Some mem /\ Linear.represents m mem.
    Proof.
      intros [[_ _ _ F] _ G _] C.
      destruct (F C) as [i [ids [mem [U [V W]]]]]. exists i,ids,mem.
      split;[unfold smem_ind;now rewrite G,U|]. auto.
    Qed.
    Theorem size a b : PageEntry.encoded a 63 b -> verifies a BI_current_memory b.
    Proof.
      intros E p st m s f base vs es lab ret outs A P T.
      apply Current_memory_typing in T. destruct T as [C ->].
      destruct (available _ _ _ _ _ _ A C) as [i [ids [mem [U [V [W I]]]]]].
      destruct (PageEntry.start _ (mut p) m _ _ _ _ (position _ _ _ _ _ _ P) E eq_refl)
        as [u [Q [O [R [X [D [K L]]]]]]].
      set (v:=MemoryStep.page_value (Snapshot.pages m)).
      assert (Z:StackPut.pending (rom p) (mut p) m s base vs 28 u b Reserved).
      { constructor;try assumption.
        - exact (Prefix.running _ _ _ (position _ _ _ _ _ _ P)).
        - exact (Pop.basic _ _ K).
        - rewrite (K SP eq_refl). exact (height _ _ _ _ _ _ P).
        - rewrite (K SP eq_refl). exact (slots _ _ _ _ _ _ P). }
      change (Progress.result h hs p st m s f base vs BI_current_memory es b
        (S.types vs++[typeof v])).
      apply (Progress.get h hs _ _ _ _ _ _ _ _ _ _ _ 28 a A P).
      - exact (@r_current_memory hf h i f mem _ st hs U W (Linear.size _ _ I)).
      - apply (StackPut.retire_value _ _ _ _ _ _ _ _ _ _ (Logic.pad 47 (rd Pages)) v Z);
          try discriminate;try reflexivity.
        + now apply size_push.
        + unfold v. rewrite (MemoryStep.page_bits _ (Linear.capped _ _ I)).
          change (u Pages=Snapshot.pages m). rewrite (K Pages eq_refl). apply (proj1 (limits _ _ _ _ _ _ A)).
    Qed.
    Theorem load a b l al off :
      E.encoded a (Payload.opcode l) al off b -> verifies a (load_op l al off) b.
    Proof.
      intros D p st m s f base vs es lab ret outs A P T.
      apply Load_typing in T. destruct T as [pre [T [-> [C _]]]].
      destruct (S.i32 vs pre T) as [k [rest [-> <-]]].
      destruct (available _ _ _ _ _ _ A C) as [i [ids [mem [U [V [W I]]]]]].
      pose proof (MemoryInstruction.load h hs _ _ _ _ _ _ (mut p) U W I
        _ _ _ _ _ _ _ _ _ P (proj1 (limits _ _ _ _ _ _ A)) D) as R.
      cbv zeta in R. destruct (Snapshot.memory_ok _ _ _).
      - destruct R as [v [out [t [Y [F [[Q [B [G L]]] [J K]]]]]]].
        eapply (Progress.update _ _ _ _ _ _ _ _ [VAL_int32 k] rest _ _ _ _ st f [v]);
          [apply Flow.single;exact F| | |exact Q|exact B|exact (Effects.reload _ _ _ _ _ _ _ _ _ _ _ A V W J G L)].
        + cbn [app]. rewrite S.cons. now rewrite Y.
        + lia.
      - destruct R as [F Q]. eapply (Progress.fault _ _ _ _ _ _ _ _ [VAL_int32 k] rest);
          [exact F| | |exact Q];lia.
    Qed.
    Theorem write a b w al off :
      E.encoded a (M.code w) al off b -> verifies a (store_op w al off) b.
    Proof.
      intros D p st m s f base vs es lab ret outs A P T.
      apply Store_typing in T. destruct T as [T [C _]].
      destruct (S.two vs outs T_i32 (M.kind w) T) as [[k|k|k|k] [v [rest [-> [Y [K X]]]]]];try discriminate K.
      destruct (available _ _ _ _ _ _ A C) as [i [ids [mem [U [V [W I]]]]]].
      pose proof (MemoryInstruction.store h hs _ _ _ _ _ _ (mut p) U W I
        _ _ _ _ _ _ _ _ _ _ P X (proj1 (limits _ _ _ _ _ _ A)) D) as R.
      cbv zeta in R. destruct (Snapshot.memory_ok _ _ _).
      - destruct R as [mem' [out [t [F [[Q [B [G L]]] [J [Z _]]]]]]].
        eapply (Progress.update _ _ _ _ _ _ _ _ [v;VAL_int32 k] rest _ _ _ _
          (@MemoryStep.replace_mem hf st i mem') f []);
          [apply Flow.single;exact F|exact Y| |exact Q|exact B|].
        + lia.
        + exact (Effects.store _ _ _ _ _ _ _ _ _ _ _ _ A V W J
           (PageInstruction.retained _ _ G) Z (Effects.protected _ _ _ L)).
      - destruct R as [F Q]. eapply (Progress.fault _ _ _ _ _ _ _ _ [v;VAL_int32 k] rest);
          [exact F| | |exact Q];lia.
    Qed.
    Theorem grow a b : PageEntry.encoded a 64 b -> verifies a BI_grow_memory b.
    Proof.
      intros E p st m s f base vs es lab ret outs A P T.
      apply Grow_memory_typing in T. destruct T as [pre [C [-> T]]].
      destruct (S.i32 vs pre T) as [k [rest [-> Y]]].
      destruct (available _ _ _ _ _ _ A C) as [i [ids [mem [U [V [W I]]]]]].
      destruct (limits _ _ _ _ _ _ A) as [J K].
      pose proof (PageInstruction.grow h hs _ _ _ _ _ _ (mut p) U W I _ _ _ _ _ _ P J K E) as R.
      cbv zeta in R. destruct (_ && _).
      - destruct R as [mem' [out [v [t [L [[H G] [F [Q [B [D [N [M [O _]]]]]]]]]]]]].
        eapply (Progress.update _ _ _ _ _ _ _ _ [VAL_int32 k] rest _ _ _ _
          (@MemoryStep.replace_mem hf st i mem') f [v]);
          [apply Flow.single;exact F| | |exact Q|exact B|].
        + cbn [app]. now rewrite !S.cons,L.
        + lia.
        + eapply (Effects.store _ _ _ _ _ _ _ _ _ _ _ _ A V W O D);[congruence|].
          split;[exact H|]. intros r j _ X Y0. now apply G.
      - destruct R as [out [t [L [F [_ [Q [B [Same [Pg O]]]]]]]]]. destruct Same as [Cp [Bp [Fp Mp]]].
        eapply (Progress.update _ _ _ _ _ _ _ _ [VAL_int32 k] rest _ _ _ _ st f
          [VAL_int32 int32_minus_one]);[apply Flow.single;exact F| | |exact Q|exact B|].
        + cbn [app]. now rewrite !S.cons.
        + lia.
        + eapply (Effects.reload _ _ _ _ _ _ _ _ _ _ _ A V W O);[|exact L].
          unfold Pop.context. auto.
    Qed.
  End Host.
End LinearOp.
