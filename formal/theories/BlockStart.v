(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export Records BasicControl.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Retire.
Module BlockStart.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module P:=StackPut.
  Module M:=ObjectPort.
  Module L:=Logic.Labels.
  Module B:=Logic.Bus.
  Inductive kind := Plain | Repeat | Test (n:WasmWord.W32.int).
  Definition op k := match k with Plain=>2 | Repeat=>3 | Test _=>4 end.
  Definition inputs k (vs:list value) := match k with Test n=>VAL_int32 n::vs|_=>vs end.
  Definition loop k := match k with Repeat=>true|_=>false end.
  Definition taken k := match k with
    | Test n=>negb (Linear.raw (VAL_int32 n) =? 0)
    | _=>true end.
  Definition skip_body k := negb (taken k).
  Definition result (ty:option value_type) := match ty with None=>false|_=>true end.
  Definition byte ty :=
    match ty with None=>64|Some T_i32=>127|Some T_i64=>126|Some T_f32=>125|Some T_f64=>124 end.
  Definition types (ty:option value_type) := match ty with Some t=>[t]|None=>[] end.
  Definition after rom base a b c :=
    CodePort.valid rom a /\ CodePort.valid rom b /\ CodePort.valid rom c /\
    Reader.pc a=base+2.
  Lemma enter rom mut snap s a base vs k ty b c :
    at_pc rom snap s a base vs -> Reader.byte a=Some (op k,b) ->
    Reader.byte b=Some (byte ty,c) ->
    exists t,P.pending rom mut snap s base vs 28 t c BlockType /\
      t Data=byte ty /\ t Op=op k /\ t PC=Reader.pc a+2.
  Proof.
    intros O E X.
    destruct (P.decoded rom mut snap _ _ _ _ _ _ O E)
      as [u [[T Q S R G K H V] U]].
    assert (A:Choice.classify (op k)=Choice.Block) by (destruct k;reflexivity).
    assert (D:CodePort.asks u BlockType).
    { unfold CodePort.asks,launched. repeat split;rewrite (Prefix.clock _ _ _ _ _ _ U A);
        try discriminate;reflexivity. }
    destruct (CodePort.at_byte rom mut snap u Decode BlockType b _ c Q S
      ltac:(discriminate) eq_refl ltac:(discriminate) K X D) as [F [J [Y0 [Z K0]]]].
    set (t:=CodePort.loaded u (byte ty)).
    assert (C0:CodePort.context u t).
    { intros r L0. assert (Y:t r=step u r) by (destruct r;try discriminate;reflexivity).
      rewrite Y. apply (Prefix.preserve _ _ _ _ _ _ U A);destruct r;try discriminate;reflexivity. }
    exists t. split.
    - constructor.
      + exact (join _ _ _ _ _ _ _ _ _ _ T (omit _ _ _ _ _ _ _ _ F)).
      + exact J.
      + exact Y0.
      + exact R.
      + exact (Pop.trans _ _ _ G (Pop.basic _ _ C0)).
      + exact K0.
      + now rewrite (C0 SP eq_refl).
      + now rewrite (C0 SP eq_refl).
    - split;[exact Z|]. split.
      + exact (proj2 (Prefix.observed _ _ _ _ U)).
      + destruct (CodePort.advance _ _ _ _ (proj1 (Prefix.cursor _ _ _ (position _ _ _ _ _ _ O))) E)
          as [_ [_ [B0 _]]].
        destruct (CodePort.advance _ _ _ _ (proj1 K) X) as [_ [_ [C1 _]]].
        change (CodePort.loaded u (byte ty) PC=Reader.pc a+2). rewrite (proj2 K0). lia.
  Qed.
  Definition lookup := B.read Blocks L.block_pc 7 Targets.
  Definition save_type := put Arity (inv (Logic.is B.byte 64)).
  Lemma block s k ty :
    s Op=op k -> s Data=byte ty ->
    forall r d,run L.block_type s pins r d=
       run (if op k =? 4 then B.pop IfCond else lookup) s pins r (run save_type s pins r d).
  Proof.
    intros E X r d. unfold L.block_type. rewrite !Cycle.if_run,Cycle.both_run,Cycle.if_run.
    change (truth (compute (Logic.opcode 4) s pins)) with (truth (flag (s Op =? 4))).
    change (truth (compute (inv (bor (Logic.is B.byte 64) (Logic.between B.byte 124 127))) s pins))
      with (truth (1-N.lor (flag (field 0 8 (s Data) =? 64))
        (compute (Logic.between B.byte 124 127) s pins))).
    rewrite Choice.zone. change (compute B.byte s pins) with (field 0 8 (s Data)).
    rewrite E,X,truth_flag. destruct ty as [[]|];destruct k;reflexivity.
  Qed.

  Definition before (s f:file) := forall r,
    Cycle.engine s pins r=run lookup s pins r (f r).
  Definition enabled k (f:file) := (op k =? 4) && negb (truth (f Condition)).
  Definition cost k := match k with Test _=>42%nat|_=>28%nat end.
  Lemma arity s ty : s Data=byte ty -> execute save_type s pins Arity=flag (result ty).
  Proof.
    intro X. change (1-flag (field 0 8 (s Data) =? 64)=flag (result ty)).
    rewrite X. destruct ty as [[]|];reflexivity.
  Qed.
  Theorem prepared rom mut snap s a base vs k ty b c :
    at_pc rom snap s a base (inputs k vs) -> Reader.byte a=Some (op k,b) ->
    Reader.byte b=Some (byte ty,c) ->
    exists t f ph,P.pending rom mut snap s base vs (cost k) t c ph /\ M.free ph /\
      before t f /\ CodePort.context t f /\ f PC=t PC /\
      f Op=op k /\ f Arity=flag (result ty) /\ enabled k f=skip_body k /\
      t PC=Reader.pc a+2.
  Proof.
    intros O E X. destruct (enter rom mut snap _ _ _ _ _ _ _ _ O E X)
      as [u [U [Y0 [Z T]]]].
    pose proof (P.phase_is _ _ _ _ _ _ _ _ _ _ U) as S.
    set (v:=execute save_type u pins).
    assert (G:CodePort.context u v) by (intros r R;destruct r;try discriminate;reflexivity).
    assert (G0:fixed u v) by (split;[exact (Pop.basic _ _ G)|reflexivity]).
    assert (A:v Arity=flag (result ty)) by exact (arity _ _ Y0).
    destruct k as [| |n].
    - exists u,v,BlockType. split;[exact U|]. split;[M.free_state|].
      split;[|split;[exact G|split;[reflexivity|split;[exact Z|auto]]]].
      intro r. rewrite Cycle.engine_case,S.
      change (run L.block_type u pins r (u r)=run lookup u pins r (v r)).
      now rewrite (block _ _ _ Z Y0).
    - exists u,v,BlockType. split;[exact U|]. split;[M.free_state|].
      split;[|split;[exact G|split;[reflexivity|split;[exact Z|auto]]]].
      intro r. rewrite Cycle.engine_case,S.
      change (run L.block_type u pins r (u r)=run lookup u pins r (v r)).
      now rewrite (block _ _ _ Z Y0).
    - assert (Y1:Pop.prior u (Logic.encoded IfCond) v).
      { intro r. rewrite Cycle.engine_case,S.
        change (run L.block_type u pins r (u r)=run (B.pop IfCond) u pins r (v r)).
        now rewrite (block _ _ _ Z Y0). }
      destruct (BasicControl.consume _ _ _ _ _ _ _ _ _ _ _ _ _ U
        ltac:(discriminate) eq_refl ltac:(discriminate) Y1 G0) as [t [P0 [D J]]].
      exists t,(BasicControl.condition t),IfCond. split;[exact P0|]. split;[M.free_state|].
      split;[intro r;rewrite Cycle.engine_case,(P.phase_is _ _ _ _ _ _ _ _ _ _ P0);reflexivity|].
      split;[intros r R;destruct r;try discriminate;reflexivity|].
      split;[reflexivity|]. split;[exact (eq_trans (J Op eq_refl) Z)|].
      split;[exact (eq_trans (J Arity eq_refl) A)|]. split.
      + unfold enabled. rewrite (BasicControl.test _ _ D). reflexivity.
      + exact (eq_trans (J PC eq_refl) T).
  Qed.

  Lemma query rom mut snap s base vs n u c ph f start dest alt :
    P.pending rom mut snap s base vs n u c ph ->
    M.free ph -> before u f -> CodePort.context u f -> f PC=u PC -> u PC=start+2 ->
    dest<2^32 -> alt<2^32 -> Snapshot.get snap 9 start=Some (Records.pair dest alt) ->
    exists t,P.pending rom mut snap s base vs (n+14) t c Targets /\
      t Op=f Op /\ t Arity=f Arity /\ t Condition=f Condition /\ t Data=Records.pair dest alt.
  Proof.
    intros [T O S R G K H V] W E F C0 X D A Z.
    assert (Y0:forall r,observation r=false -> r<>Done ->
      step u r=run lookup u pins r (f r)).
    { intros r U Q. rewrite read_step by exact U.
      rewrite (Cycle.run_idle u pins r (proj2 O) ltac:(rewrite S;exact (proj1 W)) eq_refl U),E.
      unfold Cycle.clear_done. destruct (reg_eq_dec Done r);congruence. }
    assert (Y1:compute L.block_pc u pins=start).
    { change (clip 32 (modulus 32+u PC-2)=start).
      rewrite (Records.dec 32 (u PC) 2 (Records.pc u (proj1 O)) ltac:(lia)). lia. }
    assert (N:launched (step u) (M.header Blocks) start Targets).
    { unfold launched. M.fields Y0. exact Y1. }
    pose proof (Records.cap _ _ D A) as B0.
    destruct (M.read rom mut snap _ _ Blocks _ _ _ O S W eq_refl
      (conj Z B0) N) as [T0 [O0 [S0 V0]]].
    set (t:=StackPort.loaded u (Records.pair dest alt)).
    assert (J:forall r,Pop.unaffected r=true -> t r=f r).
    { intros r L0. assert (I:t r=step u r) by (destruct r;try discriminate;reflexivity).
      rewrite I,Y0;destruct r;try discriminate;reflexivity. }
    assert (J0:t SP=u SP).
    { change (step u SP=u SP). rewrite Y0 by (try discriminate;reflexivity). exact (F SP eq_refl). }
    exists t. split.
    - constructor.
      + exact (join _ _ _ _ _ _ _ _ _ _ T T0).
      + exact O0.
      + exact S0.
      + exact R.
      + exact (Pop.trans _ _ _ G (Pop.lift _ _ _ J (Pop.basic _ _ F))).
      + split;[exact (proj1 K)|now rewrite (J PC eq_refl),C0,(proj2 K)].
      + now rewrite J0.
      + now rewrite J0.
    - split;[apply J;reflexivity|]. split;[apply J;reflexivity|].
      split;[apply J;reflexivity|exact V0].
  Qed.
  Definition map_entry snap a dest alt :=
    Snapshot.get snap 9 (Reader.pc a)=Some (Records.pair (Reader.pc dest) (Reader.pc alt)).
  Theorem begin_block rom mut snap s a base vs k ty b c dest alt :
    at_pc rom snap s a base (inputs k vs) -> Reader.byte a=Some (op k,b) ->
    Reader.byte b=Some (byte ty,c) -> CodePort.valid rom dest -> CodePort.valid rom alt ->
    map_entry snap a dest alt ->
    exists t,P.pending rom mut snap s base vs (cost k+14) t c Targets /\
      t Op=op k /\ t Arity=flag (result ty) /\ enabled k t=skip_body k /\
      t Data=Records.pair (Reader.pc dest) (Reader.pc alt).
  Proof.
    intros O E X D A H.
    destruct (prepared rom mut snap s a base vs k ty b c O E X)
      as [u [f [ph [U [W [V [F [K [Y0 [Z [M0 L0]]]]]]]]]]].
    destruct (query rom mut snap _ _ _ _ _ _ _ _ _ _ _ U W V F K L0
      (Records.address _ _ D) (Records.address _ _ A) H) as [t [P0 [J [T [C0 B0]]]]].
    exists t. split;[exact P0|]. rewrite J,T,Y0,Z. unfold enabled in *. now rewrite C0.
  Qed.
End BlockStart.
