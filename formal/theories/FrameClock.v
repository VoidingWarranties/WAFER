(* SPDX-License-Identifier: Apache-2.0 *)
(* A function descriptor is read before any change to the caller.
   The bottom frame accepts preloaded arguments, all nested calls
   consume arguments that are already on the stack. *)
From WAFER Require Export MoveTop CallPrefix.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Retire BranchPrefix CallPrefix.
Module FrameClock.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Record descriptor := Desc { entry:N; args:N; locals:N; result:bool }.
  Definition encoded d := R.desc (entry d) (args d) (locals d) (result d).
  Definition valid d := entry d<2^32 /\ args d<65536 /\ locals d<32768.
  Definition provided snap i d :=
    valid d /\ Snapshot.get snap 6 i=Some (encoded d).
  Definition saved (s:file) d := R.frame (s PC) (s FP) (result d) (s BP).
  Definition make snap (s:file) d := Snapshot.put snap 3 (s CP) (saved s d).
  Definition height (s:file) d := if s CP =? 0 then args d else s SP.
  Definition first s d := height s d-args d.
  Definition room (s:file) d := s CP<32767 /\ args d<=height s d.
  Definition full (s:file) d :=
    (s CP =? 32767) || (negb (s CP =? 0) && (s SP <? args d)).
  Lemma fit s d : backed s -> (full s d=false <-> room s d).
  Proof.
    intro H. pose proof (R.control _ H). unfold full,room,height.
    rewrite orb_false_iff,andb_false_iff,negb_false_iff,N.eqb_neq,N.ltb_ge.
    destruct (N.eqb_spec (s CP) 0);intuition lia.
  Qed.
  Lemma read_descriptor rom mut snap s d :
    ordinary s -> s State=number Call -> provided snap (s Aux) d ->
    let t:=StackPort.loaded s (encoded d) in
    path rom mut snap s 14 snap t /\ ordinary t /\ t State=number Descriptor /\
    t Data=encoded d /\ stable s t /\ t Aux=s Aux.
  Proof.
    intros O S [[E [X L]] F] t.
    pose proof (M.phase _ _ O S ltac:(M.free_state)) as J.
    assert (A:M.entry snap Funcs (s Aux) (encoded d)).
    { split;[exact F|exact (proj1 (R.descriptor _ _ _ (result d) E X L))]. }
    assert (Q:launched (step s) (M.header Funcs) (s Aux) Descriptor) by
      (unfold launched;M.fields J).
    destruct (M.read rom mut snap _ _ Funcs _ _ _ O S ltac:(M.free_state) eq_refl A Q)
      as [T [G [S0 D]]].
    split;[exact T|]. split;[exact G|]. split;[exact S0|]. split;[exact D|].
    split.
    - split;[intros r H;destruct r;try discriminate|];
        match goal with |- t ?r=s ?r=>change (step s r=s r) end;M.fields J.
    - change (step s Aux=s Aux). M.fields J.
  Qed.
  Lemma frame s d :
    valid d -> s Data=encoded d -> compute C.frame s pins=saved s d.
  Proof.
    intros [E [X L]] H.
    destruct (R.descriptor _ _ _ (result d) E X L) as [_ [_ [_ [_ Y0]]]].
    change (s BP*2^49+(field 63 1 (s Data)*2^48+(s FP*2^32+s PC))=saved s d).
    unfold saved,encoded,R.frame,R.triple,R.pair in *. rewrite H,Y0. lia.
  Qed.
  Definition writer d (s:file) r :=
    let f:=execute (B.write Control (Logic.pad 17 B.cp) 7 C.frame Enter) s pins r in
    match r with
    | FP=>compute C.new_fp s pins
    | SP=>height s d
    | CP|BP=>clip 15 (s CP+1)
    | PC=>entry d
    | Aux=>if entry d =? 0 then s Aux else locals d
    | _=>f
    end.

  Lemma row s d :
    ordinary s -> s State=number Descriptor -> valid d -> s Data=encoded d ->
    M.row s (if full s d then execute (B.trap 9) s pins else writer d s).
  Proof.
    intros O S [E [X L]] D r U H.
    destruct (R.descriptor _ _ _ (result d) E X L) as [_ [P0 [A0 [Y0 _]]]].
    fold (encoded d) in P0,A0,Y0. rewrite <-D in P0,A0,Y0.
    rewrite (M.phase _ _ O S ltac:(M.free_state) r U H).
    change (Cycle.controller (number Descriptor)) with C.descriptor.
    unfold C.descriptor,execute,Logic.when_. cbn [Logic.seqp fold_right].
    rewrite Cycle.if_run,!Cycle.both_run,!Cycle.if_run.
    change (compute (bor (Logic.full B.cp)
      (band (Logic.nonzero B.cp) (cmp false cGt C.nargs B.sp))) s pins)
      with (N.lor (flag (s CP =? 32767))
        (N.land (flag (negb (s CP =? 0))) (flag (s SP <? field 32 16 (s Data))))).
    change (compute (Logic.is B.cp 0) s pins) with (flag (s CP =? 0)).
    change (compute (Logic.nonzero B.word) s pins) with
      (flag (negb (field 0 32 (s Data) =? 0))).
    rewrite P0,A0,Addresses.and_flag,Addresses.or_flag,!truth_flag.
    fold (full s d). destruct (full s d);[reflexivity|].
    unfold writer,height. destruct (entry d =? 0),(s CP =? 0),r;
      try reflexivity;try exact P0;try exact A0;exact Y0.
  Qed.
  Lemma fp s d :
    backed s -> valid d -> s Data=encoded d -> room s d ->
    compute C.new_fp s pins=first s d.
  Proof.
    intros O [E [X L]] H [_ Q].
    destruct (R.descriptor _ _ _ (result d) E X L) as [_ [_ [Y0 _]]].
    fold (encoded d) in Y0. rewrite <-H in Y0.
    change ((if truth (flag (s CP =? 0)) then 0 else clip 16 (modulus 16+s SP-field 32 16 (s Data)))=first s d).
    rewrite truth_flag,Y0. unfold first,height in *. destruct (s CP =? 0);
      [now rewrite N.sub_diag|apply R.dec;[exact (bound _ O SP)|exact Q]].
  Qed.

  Definition limits (s t:file) := t Pages=s Pages /\ t MaxPages=s MaxPages.
  Lemma limit_trans s t u : limits s t -> limits t u -> limits s u.
  Proof. intros [P L] [T G]. now rewrite P,L in *. Qed.
  Definition remaining (s:file) d := if entry d =? 0 then s Aux else locals d.
  Record made (s:file) d (t:file) : Prop := {
    base:t FP=first s d;
    stack:t SP=height s d;
    pointer:t CP=s CP+1;
    bottom:t BP=s CP+1;
    next:t PC=entry d;
    aux:t Aux=remaining s d;
    pages:limits s t
  }.
  Definition build rom mut snap s d :=
    if full s d then trapped rom mut snap s 1 9
    else exists t,path rom mut snap s 14 (make snap s d) t /\ ordinary t /\
       t State=number Enter /\ made s d t.
  Theorem descriptor_step rom mut snap s d :
    ordinary s -> s State=number Descriptor -> valid d -> s Data=encoded d ->
    build rom mut snap s d.
  Proof.
    intros O S V E. pose proof (row _ _ O S V E) as J.
    unfold build. destruct (full s d) eqn:F.
    - exists (step s). split;[|M.fields J].
      exact (omit _ _ _ _ _ _ _ _ (pulse _ _ _ _ S eq_refl ltac:(discriminate))).
    - apply (fit _ _ (proj1 O)) in F. destruct F as [X H].
      assert (L:launched (step s) (128+M.header Control) (s CP) Enter) by
        (unfold launched;M.fields J).
      assert (Y0:step s Data=saved s d).
      { rewrite J by (try discriminate;reflexivity). exact (frame _ _ V E). }
      destruct (M.write rom mut snap s Descriptor Control _ _ _ O S ltac:(M.free_state) X L Y0)
        as [T [A D]].
      exists (StackPort.result s). split;[exact T|]. split;[exact A|]. split;[exact D|].
      assert (K:clip 15 (s CP+1)=s CP+1) by (apply N.mod_small;change (s CP+1<32768);lia).
      change (made s d (WritePacket.finish (step s))). constructor;unfold limits;
        repeat split;match goal with
        | |- WritePacket.finish _ ?r = ?v =>change (step s r=v)
        end;rewrite J by (try discriminate;reflexivity);try reflexivity;try exact K.
      exact (fp _ _ (proj1 O) V E (conj X H)).
  Qed.
  Lemma context s t : stable s t ->
    forall d, saved s d=saved t d /\ height s d=height t d /\ first s d=first t d /\
      full s d=full t d /\ s CP=t CP /\ limits s t.
  Proof.
    intros [G K] d. unfold saved,first,height,full,limits.
    rewrite K,(G CP eq_refl),(G BP eq_refl),(G FP eq_refl),(G SP eq_refl),
      (G Pages eq_refl),(G MaxPages eq_refl). auto 8.
  Qed.
  Theorem call_frame rom mut snap s d :
    ordinary s -> s State=number Call -> provided snap (s Aux) d ->
    if full s d then trapped rom mut snap s 15 9
    else exists t,path rom mut snap s 28 (make snap s d) t /\ ordinary t /\
       t State=number Enter /\ made s d t.
  Proof.
    intros O S P0.
    destruct (read_descriptor rom mut snap s d O S P0) as [T [H [D [Q [G Y0]]]]].
    destruct (context _ _ G d) as [V [L [A [U [K F]]]]].
    pose proof (descriptor_step rom mut snap _ _ H D (proj1 P0) Q) as M0.
    unfold build in M0. rewrite <-U in M0. destruct (full s d).
    - destruct M0 as [t [R0 E]]. exists t. split;[exact (join _ _ _ _ _ _ _ _ _ _ T R0)|exact E].
    - destruct M0 as [t [R0 [O0 [S0 B0]]]]. exists t. split.
      + unfold make in *. rewrite <-K,<-V in R0. exact (join _ _ _ _ _ _ _ _ _ _ T R0).
      + split;[exact O0|]. split;[exact S0|]. destruct B0 as [X1 X2 X3 X4 X5 X6 X7].
        unfold remaining in X6. rewrite Y0 in X6. rewrite <-A in X1. rewrite <-L in X2. rewrite <-K in X3,X4.
        constructor;try assumption. exact (limit_trans _ _ _ F X7).
  Qed.
End FrameClock.
