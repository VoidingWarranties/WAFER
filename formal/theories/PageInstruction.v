(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export PageEntry PageRun.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror PhysicalState Peripheral Machine Retire.
Module PageInstruction.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition same (s t:file) :=
    t CP=s CP /\ t BP=s BP /\ t FP=s FP /\ t MaxPages=s MaxPages.
  Lemma combine s t u : same s t -> same t u -> same s u.
  Proof. unfold same. intros [A [B [C D]]] [E [F [G H]]]. now rewrite E,F,G,H. Qed.
  Lemma retained s t : Pop.context s t -> same s t.
  Proof. intros [A [B [C [D E]]]]. unfold same. auto. Qed.
  Lemma frame s (ph:phase) :
    ordinary s -> s State=number ph -> (ph=Grow \/ ph=Grown \/ ph=Reserved) ->
    same s (StackPort.result s) /\ StackPort.result s PC=s PC.
  Proof.
    intros O S D. change (same s (step s) /\ step s PC=s PC).
    unfold same. destruct D as [ -> | [ -> | -> ] ];repeat split;
      apply (keep _ _ _ O S);try discriminate;reflexivity.
  Qed.
  Lemma resume rom snap s a b base vs u t v :
    Prefix.ready rom s a -> CodePort.located rom u b ->
    u SP=base+N.of_nat (length vs) -> Operands.stack snap (u SP) vs ->
    ordinary t -> t State=number Fetch -> t SP=u SP+1 ->
    same s t -> t PC=u PC ->
    at_pc rom (StackPort.added snap (u SP) (Linear.raw v)) t b base (v::vs).
  Proof.
    intros P [A B] H F O S Q [E _] K. constructor.
    - constructor;[exact O|exact S|rewrite E;exact (Prefix.running _ _ _ P)|].
      split;[exact A|now rewrite K].
    - cbn [length]. rewrite Nat2N.inj_succ. lia.
    - rewrite Q. now apply Operands.pushed.
  Qed.
  Lemma preserve_values snap tmp h vs :
    Operands.stack snap h vs -> (forall j, Snapshot.get tmp 2 j=Snapshot.get snap 2 j) ->
    Operands.stack tmp h vs.
  Proof.
    revert h. induction vs;intros h H E;[exact I|]. destruct H as [L [V A]].
    split;[exact L|]. split;[now rewrite E|now apply IHvs].
  Qed.
  Section Abstract.
    Context {hf:eqtype.Equality.type} (h:host hf)
      (hs:eqtype.Equality.sort (host_state h))
      (st:store_record (eqtype.Equality.sort hf)) (f:datatypes.frame) (i:nat)
      (m:memory) (snap:Snapshot.store) (rom mut:list N).
    Hypotheses (index:@smem_ind hf st (f_inst f) = Some i)
               (entry:nth_error (s_mems st) i = Some m)
               (image:Linear.represents snap m).
    Theorem size s a b base vs :
      at_pc rom snap s a base vs -> s Pages=Snapshot.pages snap -> s SP<65535 ->
      PageEntry.encoded a 63 b ->
      exists v snap' t, typeof v=T_i32 /\
        MemoryStep.step h hs st f [AI_basic BI_current_memory] st [MemoryStep.const v] /\
        successful rom mut snap s base (v::vs) 42 snap' t b /\
        Linear.represents snap' m /\ t Pages=Snapshot.pages snap'.
    Proof.
      intros [P H A] M L E.
      destruct (PageEntry.start rom mut snap s 63 a b P E eq_refl)
        as [u [T [O [S [X [D [G C]]]]]]].
      assert (R:u SP=s SP) by (apply G;reflexivity).
      assert (U:u Pages=Snapshot.pages snap) by now rewrite (G Pages eq_refl).
      destruct (PageRun.size_run h hs st f i m snap rom mut index entry image u O S X
        ltac:(now rewrite D) ltac:(lia) U) as [v [t [Tv [J [W [N [F [Q [B Z]]]]]]]]].
      assert (Y0:fixed u t).
      { rewrite Z. apply (trans _ (step u));[Retire.frame O S|apply Retire.write]. }
      pose proof (Pop.trans _ _ _ (Pop.basic _ _ G) (proj1 Y0)) as K.
      exists v,(PageRun.stack snap u v),t. split;[exact Tv|]. split;[exact J|]. split.
      - split;[exact (join _ _ _ _ _ _ _ _ _ _ T (omit _ _ _ _ _ _ _ _ W))|]. split.
        + exact (resume rom snap s a b base vs u t v P C ltac:(lia) ltac:(now rewrite R) N F Q
            (retained _ _ K) (proj2 Y0)).
        + split;[exact K|]. intros r j I D0. apply Operands.put;[exact I|lia].
      - split;[exact B|]. destruct K as [_ [_ [_ [D0 _]]]]. now rewrite D0,M.
    Qed.

    Definition protected out h :=
      Snapshot.limit out=Snapshot.limit snap /\
      forall r a,(r<>0 \/ a<>1) -> (r<>2 \/ a<h) -> Snapshot.get out r a=Snapshot.get snap r a.
    Theorem grow s a b base vs k :
      at_pc rom snap s a base (VAL_int32 k::vs) -> s Pages=Snapshot.pages snap ->
      s MaxPages=Snapshot.limit snap -> PageEntry.encoded a 64 b ->
      let n:=Snapshot.pages snap + MemoryPort.target k in
      if (n<=?65536) && (n<=?Snapshot.limit snap) then
        exists m' snap' v t, typeof v=T_i32 /\ protected snap' base /\
          MemoryStep.step h hs st f (MemoryStep.growth k)
            (MemoryStep.replace_mem st i m') [MemoryStep.const v] /\
          path rom mut snap s 66 snap' t /\
          at_pc rom snap' t b base (v::vs) /\ same s t /\
          t Pages=n /\ Snapshot.pages snap'=n /\
          Linear.represents snap' m' /\
          (forall j, Snapshot.data snap' 4 j=Snapshot.data snap 4 j) /\
          (forall j, Snapshot.pages snap*65536<=j -> Snapshot.data snap' 4 j=0)
      else
        let v:=VAL_int32 int32_minus_one in
        exists snap' t, Operands.intact snap snap' base /\
          MemoryStep.step h hs st f (MemoryStep.growth k) st [MemoryStep.const v] /\
          mem_grow m (MemoryPort.target k)=None /\
          path rom mut snap s 56 snap' t /\
          at_pc rom snap' t b base (v::vs) /\ same s t /\
          t Pages=s Pages /\ Linear.represents snap' m.
    Proof.
      intros P L M E n. destruct (PageEntry.growing rom mut snap s a b base k vs P E)
        as [u [T [O [S [D [H [F [A [G C]]]]]]]]].
      pose proof (retained _ _ G) as G0. destruct G as [_ [_ [_ [U V]]]].
      pose proof (PageRun.grow_run h hs st f i m snap rom mut index entry image
        u k O S D ltac:(now rewrite U) ltac:(now rewrite V) F) as Z.
      destruct (frame _ _ O S (or_introl eq_refl)) as [I Y0].
      pose proof (combine _ _ _ G0 I) as G1. cbv zeta in Z. fold n in Z.
      destruct (_ && _).
      - destruct Z as [m' [snap' [v [t [Tv [J [Q [N [W [B [R [R0 [X [Y1 [Y2 K]]]]]]]]]]]]]]].
        destruct K as [O1 [S1 [D1 [tmp [Z Z0]]]]].
        destruct (frame _ _ O1 S1 (or_intror (or_introl eq_refl))) as [I2 P2].
        assert (Y3:same s t) by (rewrite D1;exact (combine _ _ _ G1 I2)).
        assert (Y4:t PC=u PC) by now rewrite D1,P2.
        assert (J0:Operands.stack tmp (u SP) vs).
        { destruct (Snapshot.growth _ _ _ Z) as [_ [_ [_ [_ G]]]].
          apply (preserve_values _ _ _ _ A). intro j. apply G. left. discriminate. }
        exists m',snap',v,t. split;[exact Tv|]. split.
        { rewrite Z0. destruct (Snapshot.growth _ _ _ Z) as [_ [_ [_ [Lim Eq]]]].
          split;[exact Lim|]. intros r j C1 C2. unfold StackPort.added.
          rewrite Snapshot.distinct by lia. now apply Eq. }
        split;[exact J|].
        split;[exact (join _ _ _ _ _ _ _ _ _ _ T (omit _ _ _ _ _ _ _ _ Q))|]. split.
        + rewrite Z0. exact (resume rom tmp s a b base vs u t v
            (position _ _ _ _ _ _ P) C H J0 N W B Y3 Y4).
        + split;[exact Y3|]. split;[exact R|]. split;[exact R0|].
          split;[exact X|]. now split.
      - destruct Z as [t [J [Q [W [N [B [F0 [R [X D1]]]]]]]]].
        exists (PageRun.stack snap u (VAL_int32 int32_minus_one)),t. split.
        { intros r j D0 G0'. apply Operands.put;[exact D0|lia]. }
        split;[exact J|]. split;[exact Q|].
        split;[exact (join _ _ _ _ _ _ _ _ _ _ T (omit _ _ _ _ _ _ _ _ W))|].
        split.
        + apply (resume rom snap s a b base vs u t _ (position _ _ _ _ _ _ P)
            C H A N B F0);now rewrite D1.
        + split;[now rewrite D1|]. split;[now rewrite R|exact X].
    Qed.
  End Abstract.
End PageInstruction.
