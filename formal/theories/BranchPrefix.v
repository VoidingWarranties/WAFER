(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export CloseLabel.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Retire.
Module BranchPrefix.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module M:=ObjectPort.
  Module P:=StackPut.
  Module B:=Logic.Bus.
  Module L:=Logic.Labels.
  Lemma advance rom mut snap s base vs n u b ph t (p:phase) k c :
    P.pending rom mut snap s base vs n u b ph ->
    path rom mut snap u k snap t -> ordinary t -> t State=number p ->
    CodePort.located rom t c -> CodePort.context u t ->
    P.pending rom mut snap s base vs (n+k) t c p.
  Proof.
    intros [T O S R G K H V] A0 O0 Y0 K0 F. constructor.
    - exact (join _ _ _ _ _ _ _ _ _ _ T A0).
    - exact O0.
    - exact Y0.
    - exact R.
    - exact (Pop.trans _ _ _ G (Pop.basic _ _ F)).
    - exact K0.
    - now rewrite (F SP eq_refl).
    - now rewrite (F SP eq_refl).
  Qed.
  Definition stable (s t:file) := CodePort.context s t /\ t PC=s PC.
  Lemma once rom mut snap s base vs n u b ph (p:phase) :
    P.pending rom mut snap s base vs n u b ph -> M.free ph ->
    step u State=number p -> stable u (step u) ->
    P.pending rom mut snap s base vs (n+1) (step u) b p.
  Proof.
    intros Q D H [G F]. destruct (M.single rom mut snap u ph
      (P.normal _ _ _ _ _ _ _ _ _ _ Q) (P.phase_is _ _ _ _ _ _ _ _ _ _ Q) D) as [A R].
    exact (advance _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q A R H
      (located _ _ _ _ (P.position _ _ _ _ _ _ _ _ _ _ Q) (conj (Pop.basic _ _ G) F)) G).
  Qed.
  Ltac stable_row E :=
    split;[intros r U0;destruct r;try discriminate|];rewrite E by (try discriminate;reflexivity);reflexivity.
  Theorem direct rom mut snap s a base vs j b c :
    at_pc rom snap s a base vs -> Reader.byte a=Some (12,b) ->
    Reader.u32 b=Some (j,c) ->
    exists es t,LebRun.stream b c es /\
      P.pending rom mut snap s base vs (Prefix.cost es+1) t c Branch /\ t Aux=j.
  Proof.
    intros A E X. destruct (P.index rom mut snap _ _ _ _ _ _ _ _ A E eq_refl eq_refl X)
      as [es [u [F [Q [U [A0 B0]]]]]].
    pose proof (M.dispatch _ _ (P.normal _ _ _ _ _ _ _ _ _ _ Q)
      (P.phase_is _ _ _ _ _ _ _ _ _ _ Q) U) as G.
    exists es,(step u). split;[exact F|]. split.
    - apply (once _ _ _ _ _ _ _ _ _ _ _ Q ltac:(M.free_state)).
      + M.fields G.
      + stable_row G.
    - rewrite G by (try discriminate;reflexivity). exact A0.
  Qed.
  Definition switch (op:N) := if op =? 13 then BrIf else Switch.
  Lemma pop rom mut snap s a base vs x j b c n :
    at_pc rom snap s a base (VAL_int32 n::vs) -> Reader.byte a=Some (x,b) ->
    x=13 \/ x=14 -> Reader.u32 b=Some (j,c) ->
    exists es t,LebRun.stream b c es /\
      P.pending rom mut snap s base vs (Prefix.cost es+14) t c (switch x) /\
      t Op=x /\ t Aux=j /\ field 0 32 (t Data)=Linear.raw (VAL_int32 n).
  Proof.
    intros A E K X.
    destruct (P.index rom mut snap _ _ _ _ _ _ _ _ A E
      ltac:(destruct K as [->| ->];reflexivity) ltac:(destruct K as [->| ->];reflexivity) X)
      as [es [u [F [Q [U [A0 B0]]]]]].
    assert (T:Pop.prior u (Logic.encoded (switch x)) u).
    { intro r. rewrite (Dispatch.engine _ _ (P.phase_is _ _ _ _ _ _ _ _ _ _ Q)),U.
      destruct K as [->| ->];reflexivity. }
    destruct (BasicControl.consume _ _ _ _ _ _ _ _ _ _ _ _ _ Q ltac:(discriminate) eq_refl
      ltac:(discriminate) T ltac:(apply Retire.unchanged;intros;reflexivity)) as [t [P0 [D G]]].
    exists es,t. split;[exact F|]. split;[exact P0|]. rewrite (G Op eq_refl),(G Aux eq_refl),D.
    split;[exact U|]. split;[exact A0|]. apply Records.small,Operands.raw32.
  Qed.

  Definition zero n := Linear.raw (VAL_int32 n) =? 0.
  Theorem conditional rom mut snap s a base vs j b c n :
    at_pc rom snap s a base (VAL_int32 n::vs) -> Reader.byte a=Some (13,b) ->
    Reader.u32 b=Some (N.of_nat j,c) ->
    reduce_simple [MemoryStep.const (VAL_int32 n);AI_basic (BI_br_if j)]
      (if zero n then [] else [AI_basic (BI_br j)]) /\
    exists es t,LebRun.stream b c es /\
      P.pending rom mut snap s base vs (Prefix.cost es+14+1) t c
        (if zero n then Fetch else Branch) /\ t Aux=N.of_nat j.
  Proof.
    intros A E X. split.
    - unfold zero. destruct (N.eqb_spec (Linear.raw (VAL_int32 n)) 0) as [Y0|Y0].
      + apply rs_br_if_false. now apply OpenLabel.test.
      + apply rs_br_if_true. now rewrite <-OpenLabel.test.
    - destruct (pop rom mut snap _ _ _ _ _ _ _ _ _ A E (or_introl eq_refl) X)
        as [es [u [F [Q [U [A0 B0]]]]]].
      assert (G:M.row u (execute (Logic.goto (if zero n then Fetch else Branch)) u pins)).
      { intros r R D. rewrite (M.phase _ BrIf (P.normal _ _ _ _ _ _ _ _ _ _ Q)
          (P.phase_is _ _ _ _ _ _ _ _ _ _ Q) ltac:(M.free_state) r R D).
        change (Cycle.controller (number BrIf)) with
          (either (Logic.nonzero B.word) (Logic.goto Branch) (Logic.goto Fetch)).
        unfold execute. rewrite Cycle.if_run.
        change (truth (compute (Logic.nonzero B.word) u pins)) with
          (truth (flag (negb (field 0 32 (u Data) =? 0)))).
        rewrite B0,truth_flag. unfold zero. now destruct (Linear.raw (VAL_int32 n) =? 0). }
      exists es,(step u). split;[exact F|]. split.
      + apply (once _ _ _ _ _ _ _ _ _ _ _ Q ltac:(M.free_state)).
        * rewrite G by (try discriminate;reflexivity). now destruct (zero n).
        * stable_row G.
      + rewrite G by (try discriminate;reflexivity). exact A0.
  Qed.

  Definition selector n := Linear.raw (VAL_int32 n).
  Theorem table rom mut snap s a base vs len b c n :
    at_pc rom snap s a base (VAL_int32 n::vs) -> Reader.byte a=Some (14,b) ->
    Reader.u32 b=Some (len,c) ->
    exists es t,LebRun.stream b c es /\
      P.pending rom mut snap s base vs (Prefix.cost es+14+1) t c Pick /\
      t Op=14 /\ t Aux=N.min (selector n) len.
  Proof.
    intros A E X. destruct (pop rom mut snap _ _ _ _ _ _ _ _ _ A E (or_intror eq_refl) X)
      as [es [u [F [Q [U [A0 B0]]]]]].
    pose proof (M.phase _ Switch (P.normal _ _ _ _ _ _ _ _ _ _ Q)
      (P.phase_is _ _ _ _ _ _ _ _ _ _ Q) ltac:(M.free_state)) as G.
    exists es,(step u). split;[exact F|]. split.
    - apply (once _ _ _ _ _ _ _ _ _ _ _ Q ltac:(M.free_state));[M.fields G|stable_row G].
    - split;rewrite G by (try discriminate;reflexivity);[exact U|].
      change ((if truth (flag (field 0 32 (u Data) <? u Aux))
        then field 0 32 (u Data) else u Aux)=N.min (selector n) len).
      unfold selector. rewrite truth_flag,B0,A0.
      destruct (N.ltb_spec (Linear.raw (VAL_int32 n)) len);lia.
  Qed.
End BranchPrefix.
