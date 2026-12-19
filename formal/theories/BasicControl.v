(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export StackPut.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Retire.
Module BasicControl.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module P:=StackPut.
  Lemma finish rom mut snap s base vs u b x k :
    P.pending rom mut snap s base vs 14 u b Decode ->
    Prefix.sees rom u x b -> Choice.classify x=k ->
    (forall r,important r=true -> original (Choice.patch_for k) r=None) ->
    step u State=number Fetch ->
    forall ws,step u SP=base+N.of_nat (length ws) -> Operands.stack snap (step u SP) ws ->
    successful rom mut snap s base ws 15 snap (step u) b.
  Proof.
    intros [T O S R G K H F] V E A D ws Y0 Z.
    assert (J:fixed u (step u)).
    { apply Retire.unchanged. intros r W.
      apply (Prefix.preserve _ _ _ _ _ _ V E);[destruct r;try discriminate;reflexivity|
        intro Q;subst;discriminate|apply A,W]. }
    apply P.reached. constructor.
    - exact (join _ _ _ _ _ _ _ _ _ _ T (omit _ _ _ _ _ _ _ _ (pulse _ _ _ _ S eq_refl ltac:(discriminate)))).
    - exact (proj1 (Prefix.observed _ _ _ _ V)).
    - exact D.
    - exact R.
    - exact (Pop.trans _ _ _ G (proj1 J)).
    - exact (located _ _ _ _ K J).
    - exact Y0.
    - exact Z.
  Qed.
  Theorem unreachable rom mut snap s a b :
    Prefix.ready rom s a -> Reader.byte a=Some (0,b) ->
    reduce_simple [AI_basic BI_unreachable] [AI_trap] /\
    trapped rom mut snap s 15 1.
  Proof.
    intros O E. split;[apply rs_unreachable|].
    destruct (Prefix.seen rom mut snap _ _ _ _ O E) as [u [T [V F]]].
    exists (step u). split.
    - exact (omit _ _ _ _ _ _ _ _ (Path.compose T
        (pulse _ _ _ _ (Prefix.decode _ _ _ _ V) eq_refl ltac:(discriminate)))).
    - split;rewrite (Prefix.clock _ _ _ _ Choice.Unreachable _ V eq_refl);try discriminate;reflexivity.
  Qed.
  Theorem nop rom mut snap s a base vs b :
    at_pc rom snap s a base vs -> Reader.byte a=Some (1,b) ->
    reduce_simple [AI_basic BI_nop] [] /\
    exists t,successful rom mut snap s base vs 15 snap t b.
  Proof.
    intros O E. split;[apply rs_nop|].
    destruct (P.decoded rom mut snap _ _ _ _ _ _ O E) as [u [Q V]].
    exists (step u). apply (finish _ _ _ _ _ _ _ _ _ Choice.Nop Q V eq_refl).
    - intros r R;destruct r;try discriminate;reflexivity.
    - rewrite (Prefix.clock _ _ _ _ Choice.Nop _ V eq_refl);try discriminate;reflexivity.
    - rewrite (Prefix.preserve _ _ _ _ Choice.Nop SP V eq_refl eq_refl ltac:(discriminate) eq_refl).
      exact (P.height _ _ _ _ _ _ _ _ _ _ Q).
    - rewrite (Prefix.preserve _ _ _ _ Choice.Nop SP V eq_refl eq_refl ltac:(discriminate) eq_refl).
      exact (P.stack _ _ _ _ _ _ _ _ _ _ Q).
  Qed.
  Theorem drop rom mut snap s a base v vs b :
    at_pc rom snap s a base (v::vs) -> Reader.byte a=Some (26,b) ->
    reduce_simple [MemoryStep.const v;AI_basic BI_drop] [] /\
    exists t,successful rom mut snap s base vs 15 snap t b.
  Proof.
    intros O E. split;[apply rs_drop|].
    destruct (P.decoded rom mut snap _ _ _ _ _ _ O E) as [u [Q V]].
    pose proof (P.height _ _ _ _ _ _ _ _ _ _ Q) as H.
    cbn [length] in H. rewrite Nat2N.inj_succ in H.
    destruct (Operands.popped _ _ _ _ (P.stack _ _ _ _ _ _ _ _ _ _ Q)) as [L [_ T]].
    assert (D:step u SP=u SP-1).
    { rewrite (Prefix.clock _ _ _ _ Choice.Drop SP V eq_refl eq_refl ltac:(discriminate)).
      exact (Pop.tos _ (proj1 (P.normal _ _ _ _ _ _ _ _ _ _ Q)) L). }
    exists (step u). apply (finish _ _ _ _ _ _ _ _ _ Choice.Drop Q V eq_refl).
    - intros r R;destruct r;try discriminate;reflexivity.
    - rewrite (Prefix.clock _ _ _ _ Choice.Drop _ V eq_refl);try discriminate;reflexivity.
    - lia.
    - now rewrite D.
  Qed.

  Theorem consume rom mut snap s base v vs n u b ph (dest:phase) f :
    P.pending rom mut snap s base (v::vs) n u b ph ->
    number ph<>number Issue -> Cycle.bus (number ph)=false -> number ph<>number Halt ->
    Pop.prior u (Logic.encoded dest) f -> fixed u f ->
    exists t,P.pending rom mut snap s base vs (n+14) t b dest /\
      t Data=Linear.raw v /\ (forall r,Pop.unaffected r=true -> t r=f r).
  Proof.
    intros [T O S R G K H F] I B0 A E J.
    cbn [length] in H. rewrite Nat2N.inj_succ in H.
    destruct (Operands.popped _ _ _ _ F) as [L [Q Z]].
    destruct (Pop.consume rom mut snap _ _ _ _ _ _ O S I B0 A E
      (Pop.coded _ dest eq_refl u) L Q) as [U [D [X [M [Y0 W]]]]].
    eexists. split;[|exact (conj Y0 W)]. constructor.
    - exact (join _ _ _ _ _ _ _ _ _ _ T (omit _ _ _ _ _ _ _ _ U)).
    - exact D.
    - exact X.
    - exact R.
    - exact (Pop.trans _ _ _ G (Pop.lift _ _ _ W (proj1 J))).
    - exact (located _ _ _ _ K (conj (Pop.lift _ _ _ W (proj1 J))
        (eq_trans (W PC eq_refl) (proj2 J)))).
    - unfold Pop.top in M. lia.
    - now rewrite M.
  Qed.
  Definition save_op u := execute (put Op Logic.Bus.byte) u pins.
  Lemma decode_pop rom u x b (ph:phase) :
    Prefix.sees rom u x b -> Choice.handler (Choice.classify x)=Logic.Bus.pop ph ->
    Pop.prior u (Logic.encoded ph) (save_op u) /\ fixed u (save_op u).
  Proof.
    intros V E. split.
    - intro r. rewrite Cycle.engine_case,(Prefix.decode _ _ _ _ V).
      change (execute Logic.DecodeUnit.decode u pins r=
        run (Logic.Bus.pop ph) u pins r (save_op u r)).
      rewrite Choice.class. assert (L:compute Logic.Bus.byte u pins=x).
      { change (field 0 8 (u Data)=x).
        rewrite (Prefix.data _ _ _ _ V),NumWords.low. apply N.mod_small. exact (Prefix.small _ _ _ _ V). }
      rewrite L. unfold Choice.patch_for,execute. now rewrite E,Cycle.both_run.
    - apply Retire.unchanged. intros r L. destruct r;try discriminate;reflexivity.
  Qed.
  Definition condition u := execute (put Condition (Logic.nonzero Logic.Bus.word)) u pins.
  Definition right u := execute (put Y Logic.x) u pins.
  Definition selector := mux (rd Condition) Logic.x Logic.y.
  Definition choose n (v1 v2:value) :=
    if Linear.raw (VAL_int32 n) =? 0 then v2 else v1.
  Lemma test u n : u Data=Linear.raw (VAL_int32 n) ->
    truth (condition u Condition)=negb (Linear.raw (VAL_int32 n) =? 0).
  Proof.
    intro E. change (truth (flag (negb (field 0 32 (u Data) =? 0)))=negb (Linear.raw (VAL_int32 n) =? 0)).
    rewrite truth_flag,E,NumWords.low. unfold clip. now rewrite (N.mod_small _ (modulus 32) (Operands.raw32 n)).
  Qed.
  Lemma selects n v1 v2 :
    reduce_simple [MemoryStep.const v1;MemoryStep.const v2;MemoryStep.const (VAL_int32 n);
      AI_basic BI_select] [MemoryStep.const (choose n v1 v2)].
  Proof.
    unfold choose. destruct (N.eqb_spec (Linear.raw (VAL_int32 n)) 0) as [E|E].
    - apply rs_select_false. change (WasmWord.raw false n=0) in E.
      pose proof (WasmWord.canonical false n) as H. rewrite E in H.
      change (VAL_int32 (Wasm_int.int_zero i32m)=VAL_int32 n) in H. now inversion H.
    - apply rs_select_true. intro K. apply E. rewrite K. reflexivity.
  Qed.

  Theorem select rom mut snap s a base vs n v1 v2 b :
    at_pc rom snap s a base (VAL_int32 n::v2::v1::vs) -> Reader.byte a=Some (27,b) ->
    reduce_simple [MemoryStep.const v1;MemoryStep.const v2;MemoryStep.const (VAL_int32 n);
      AI_basic BI_select] [MemoryStep.const (choose n v1 v2)] /\
    exists t,successful rom mut snap s base (choose n v1 v2::vs) 70
      (StackPort.added snap (base+N.of_nat (length vs)) (Linear.raw (choose n v1 v2))) t b.
  Proof.
    intros O E. split;[apply selects|].
    destruct (P.decoded rom mut snap _ _ _ _ _ _ O E) as [u [Q V]].
    destruct (decode_pop _ _ _ _ SelectCond V eq_refl) as [T F].
    destruct (consume _ _ _ _ _ _ _ _ _ _ _ _ _ Q ltac:(discriminate) eq_refl ltac:(discriminate)
      T F) as [c [C0 [N _]]].
    assert (A0:Pop.prior c (Logic.encoded SelectR) (condition c)).
    { intro r. rewrite Cycle.engine_case,(P.phase_is _ _ _ _ _ _ _ _ _ _ C0). reflexivity. }
    assert (A1:fixed c (condition c)) by
      (apply Retire.unchanged;intros r L;destruct r;try discriminate;reflexivity).
    destruct (consume _ _ _ _ _ _ _ _ _ _ _ _ _ C0 ltac:(discriminate) eq_refl ltac:(discriminate)
      A0 A1) as [d [D [Y0 B0]]].
    assert (A2:Pop.prior d (Logic.encoded SelectL) (right d)).
    { intro r. rewrite Cycle.engine_case,(P.phase_is _ _ _ _ _ _ _ _ _ _ D). reflexivity. }
    assert (A3:fixed d (right d)) by
      (apply Retire.unchanged;intros r L;destruct r;try discriminate;reflexivity).
    destruct (consume _ _ _ _ _ _ _ _ _ _ _ _ _ D ltac:(discriminate) eq_refl ltac:(discriminate)
      A2 A3) as [t [G [X B1]]].
    assert (A4:P.prior t selector).
    { intro r. rewrite Cycle.engine_case,(P.phase_is _ _ _ _ _ _ _ _ _ _ G). reflexivity. }
    assert (K:compute selector t pins=Linear.raw (choose n v1 v2)).
    { change ((if truth (t Condition) then t Data else t Y)=Linear.raw (choose n v1 v2)).
      rewrite (B1 Condition eq_refl),(B1 Y eq_refl),X.
      change ((if truth (d Condition) then Linear.raw v1 else d Data)=Linear.raw (choose n v1 v2)).
      rewrite (B0 Condition eq_refl),(test c n N),Y0.
      unfold choose. destruct (Linear.raw (VAL_int32 n) =? 0);reflexivity. }
    pose proof (P.retire_value _ _ _ _ _ _ _ _ _ _ _ _ G
      ltac:(discriminate) eq_refl ltac:(discriminate) A4 K) as Z.
    unfold P.retire in Z. destruct (N.eqb_spec (base+N.of_nat (length vs)) 65535);[|exact Z].
    pose proof (Retire.height _ _ _ _ _ _ O) as H. cbn [length] in H.
    pose proof (bound _ (proj1 (Prefix.live _ _ _ (Retire.position _ _ _ _ _ _ O))) SP) as M.
    change (s SP<65536) in M. lia.
  Qed.
End BasicControl.
