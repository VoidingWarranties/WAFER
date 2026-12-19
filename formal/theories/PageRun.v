(* SPDX-License-Identifier: Apache-2.0 *)
(* Successful growth commits page count then pushes the old size.
   A rejected growth produces a value without a control-space write. *)
From Sable Require Export MemoryRun.
From Coq Require Import List NArith ZArith Lia Bool.
Import ListNotations Mirror PhysicalState Peripheral Machine.
Module PageRun.
  Local Open Scope N_scope.
  Local Opaque Clock.next step.
  Lemma growth rom mut snap s snap' n :
    ordinary s -> s State=number Grow ->
    s Pages<=65536 -> Addresses.total s<=65536 -> Addresses.total s<=s MaxPages ->
    launched (step s) 176 1 Grown -> step s Data=n -> n<=65536 ->
    Snapshot.change [] snap Linear.growth n=Some snap' ->
    let t:=StackPort.result s in
    Path.moves (Snapshot.closed rom mut) snap Idle s 10 [Write Linear.growth n] snap' Idle t /\
    ordinary t /\ t State=number Grown /\ t SP=s SP.
  Proof.
    intros O S G J U L D B C t.
    pose proof (normal _ O ltac:(rewrite S;discriminate)) as N.
    assert (E:n=step s Data mod Octets.radix (size Linear.growth)).
    { rewrite D. symmetry. apply N.mod_small. change (n<4294967296). lia. }
    assert (R:write (Snapshot.closed rom mut) snap Linear.growth n=Some snap') by exact C.
    destruct (sending _ _ _ _ _ N L eq_refl _ _ _ _ eq_refl eq_refl E R) as [P [T H]].
    split;[exact (Path.compose (pulse _ _ _ _ S eq_refl ltac:(discriminate)) P)|].
    split;[exact T|]. split;[exact H|]. change (step s SP=s SP).
    assert (Q:Addresses.too_large s=false) by (apply not_true_iff_false;rewrite Addresses.too_large_iff;lia).
    rewrite read_step by reflexivity. rewrite (Cycle.run_idle s pins SP (proj2 O) ltac:(rewrite S;discriminate) eq_refl eq_refl).
    now rewrite (Addresses.decide _ _ _ S G),Q.
  Qed.
  Section Abstract.
    Context {hf:eqtype.Equality.type} (h:host hf)
      (hs:eqtype.Equality.sort (host_state h))
      (st:store_record (eqtype.Equality.sort hf)) (f:frame) (i:nat)
      (m:memory) (snap:Snapshot.store) (rom mut:list N).
    Hypotheses (index:@smem_ind hf st (f_inst f) = Some i)
               (entry:nth_error (s_mems st) i = Some m)
               (image:Linear.represents snap m).
    Let io:=Snapshot.closed rom mut.
    Definition stack s v := StackPort.added snap (s SP) (Linear.raw v).
    Definition event s v := Write (StackPort.slot (s SP)) (Linear.raw v).
    Theorem size_run s :
      ordinary s -> s State=number Reserved -> s Op=63 ->
      Words.field 0 8 (s Data)=0 -> s SP<65535 -> s Pages=Snapshot.pages snap ->
      exists v t, typeof v=T_i32 /\
        MemoryStep.step h hs st f [AI_basic BI_current_memory] st [MemoryStep.const v] /\
        Path.moves io snap Idle s 14 [event s v] (stack s v) Idle t /\
        ordinary t /\ t State=number Fetch /\ t SP=s SP+1 /\
        Linear.represents (stack s v) m /\ t=StackPort.result s.
    Proof.
      intros O S A D L P.
      destruct (MemoryStep.size_step h hs st f i m snap index entry image
        s pins (proj2 O) eq_refl S A D L P) as [v [Tv [J V]]].
      destruct (StackPort.push rom mut snap s Reserved _ O S ltac:(discriminate)
        eq_refl ltac:(discriminate) L V) as [G [T [H R]]].
      exists v,(StackPort.result s). split;[exact Tv|]. split;[exact J|]. split;[exact G|].
      split;[exact T|]. split;[exact H|]. split;[exact R|]. split;[now apply StackPort.memory|reflexivity].
    Qed.

    Theorem grow_run s k :
      ordinary s -> s State=number Grow -> Addresses.base s=MemoryPort.target k ->
      s Pages=Snapshot.pages snap -> s MaxPages=Snapshot.limit snap -> s SP<65535 ->
      let n:=Snapshot.pages snap + MemoryPort.target k in
      if (n<=?65536) && (n<=?Snapshot.limit snap) then
        exists m' snap' v t, typeof v=T_i32 /\
          MemoryStep.step h hs st f (MemoryStep.growth k)
            (MemoryStep.replace_mem st i m') [MemoryStep.const v] /\
          Path.moves io snap Idle s 24 [Write Linear.growth n;event s v] snap' Idle t /\
          ordinary t /\ t State=number Fetch /\ t SP=s SP+1 /\
          t Pages=n /\ Snapshot.pages snap'=n /\
          Linear.represents snap' m' /\
          (forall j, Snapshot.data snap' 4 j=Snapshot.data snap 4 j) /\
          (forall j, Snapshot.pages snap*65536<=j -> Snapshot.data snap' 4 j=0) /\
          ordinary (StackPort.result s) /\ StackPort.result s State=number Grown /\
          t=StackPort.result (StackPort.result s) /\
          exists interim, Snapshot.change [] snap Linear.growth n=Some interim /\
            snap'=StackPort.added interim (s SP) (Linear.raw v)
      else
        let v:=VAL_int32 int32_minus_one in
        exists t,
          MemoryStep.step h hs st f (MemoryStep.growth k) st [MemoryStep.const v] /\
          mem_grow m (MemoryPort.target k)=None /\
          Path.moves io snap Idle s 14 [event s v] (stack s v) Idle t /\
          ordinary t /\ t State=number Fetch /\ t SP=s SP+1 /\ t Pages=s Pages /\
          Linear.represents (stack s v) m /\ t=StackPort.result s.
    Proof.
      intros O S B P M F n.
      pose proof (MemoryStep.grow_step h hs st f i m snap index entry image
        s pins k (proj2 O) eq_refl S B P M F) as Z.
      cbv zeta in Z. fold n in Z. destruct (_ && _) eqn:E.
      - rewrite andb_true_iff,!N.leb_le in E. destruct E as [C L].
        destruct Z as [m' [snap' [v [Tv [J [H [A [D [R [V [YP [W [Q [I [G U]]]]]]]]]]]]]]].
        assert (N:Addresses.total s=n) by (unfold Addresses.total,n;lia).
        assert (X:launched (step s) 176 1 Grown).
        { unfold launched. now rewrite !read_step by reflexivity. }
        pose proof (Linear.capped _ _ image) as K.
        destruct (growth rom mut snap s snap' n O S ltac:(lia) ltac:(lia) ltac:(lia)
          X ltac:(now rewrite read_step) C Q) as [T [OT [ST PT]]].
        set (t:=StackPort.result s) in *.
        assert (JY:t Y=Linear.raw v).
        { change (step s Y=Linear.raw v). now rewrite read_step. }
        assert (JP:t Pages=n).
        { change (step s Pages=n). now rewrite read_step. }
        assert (LF:t SP<65535) by now rewrite PT.
        pose proof (MemoryStep.grown_step t pins (proj2 OT) eq_refl ST LF) as D0.
        rewrite JY in D0.
        destruct (StackPort.push rom mut snap' t Grown _ OT ST ltac:(discriminate)
          eq_refl ltac:(discriminate) LF D0) as [TV [UO [US UP]]].
        rewrite PT in TV,UP.
        exists m',(StackPort.added snap' (s SP) (Linear.raw v)),v,(StackPort.result t).
        split;[exact Tv|]. split;[exact J|]. split;[exact (Path.compose T TV)|]. split;[exact UO|].
        split;[exact US|]. split;[exact UP|]. split.
        + change (step t Pages=n). rewrite <-JP. apply (keep t Grown);try assumption;try discriminate;reflexivity.
        + split;[exact (proj1 (Snapshot.growth _ _ _ Q))|]. split;[now apply StackPort.memory|].
          split;[exact G|]. split;[exact U|]. split;[exact OT|]. split;[exact ST|].
          split;[reflexivity|]. exists snap'. now split.
      - destruct Z as [J [X [P0 W]]].
        destruct (StackPort.push rom mut snap s Grow _ O S ltac:(discriminate)
          eq_refl ltac:(discriminate) F W) as [T [A [D R]]].
        exists (StackPort.result s). split;[exact J|]. split;[exact X|].
        split;[exact T|]. split;[exact A|]. split;[exact D|]. split;[exact R|].
        split;[|split;[now apply StackPort.memory|reflexivity]]. change (step s Pages=s Pages). now rewrite read_step.
    Qed.
  End Abstract.
End PageRun.
