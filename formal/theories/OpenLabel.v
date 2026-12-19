(* SPDX-License-Identifier: Apache-2.0 *)
(* Opening a label. A loop retains its record when branched to and
   has zero branch arity even when its fall-through result is nonempty. *)
From Sable Require Export BlockStart.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Retire BlockStart.
Module OpenLabel.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition context (s t:file) :=
    t FP=s FP /\ t BP=s BP /\ t Pages=s Pages /\ t MaxPages=s MaxPages.
  Lemma trans s t u : context s t -> context t u -> context s u.
  Proof. intros [A [F [H K]]] [B0 [G [U V]]]. now rewrite A,F,H,K in *. Qed.
  Lemma core s t : Pop.context s t -> context s t.
  Proof. intros [_ T]. exact T. Qed.
  Definition branch k (c dest:Reader.cursor) := if loop k then c else dest.
  Definition body k (c alt:Reader.cursor) := if skip_body k then alt else c.
  Definition arity k ty := result ty && negb (loop k).
  Definition label k ty h c dest :=
    Records.label (Reader.pc (branch k c dest)) h (loop k) (arity k ty).
  Definition save snap a k ty h c dest :=
    Snapshot.put snap 3 a (label k ty h c dest).
  Lemma encoding t k ty c dest alt :
    t Op=BlockStart.op k -> t Arity=flag (result ty) ->
    t PC=Reader.pc c -> t Data=Records.pair (Reader.pc dest) (Reader.pc alt) ->
    Reader.pc dest<2^32 -> Reader.pc alt<2^32 ->
    compute L.record_bits t pins=label k ty (t SP) c dest.
  Proof.
    intros E X K F Y0 Z. unfold L.record_bits,L.branch_pc.
    change (N.land (t Arity) (1-flag (t Op =? 3))*2^49+(flag (t Op =? 3)*2^48+(t SP*2^32+
       (if truth (flag (t Op =? 3)) then t PC else field 0 32 (t Data))))=
        label k ty (t SP) c dest).
    rewrite E,X,K,F,(proj1 (Records.split_pair _ _ Y0 Z)).
    unfold label,arity,branch,Records.label,Records.triple,Records.pair.
    replace (op k =? 3) with (loop k) by (destruct k;reflexivity).
    replace (1-flag (loop k)) with (flag (negb (loop k))) by (destruct k;reflexivity).
    rewrite truth_flag,Addresses.and_flag. destruct (loop k);cbv beta iota zeta;lia.
  Qed.
  Definition launch : patch :=
    both (B.write Control (Logic.pad 17 B.cp) 7 L.record_bits Fetch)
      (put CP (Logic.inc B.cp)).
  Lemma target t k :
    ordinary t -> t State=number Targets -> t Op=BlockStart.op k ->
    enabled k t=skip_body k ->
    M.row t (if t CP =? 32767 then execute (B.trap 9) t pins
      else fun r=>run launch t pins r
        (if skip_body k then execute (put PC (Mirror.cut 32 32 Logic.x)) t pins r else t r)).
  Proof.
    intros O S E K r R D. rewrite (M.phase _ _ O S ltac:(M.free_state) r R D).
    change (Cycle.controller (number Targets)) with L.targets.
    unfold execute,L.targets,Logic.when_. cbn [Logic.seqp fold_right].
    rewrite Cycle.if_run,!Cycle.both_run,Cycle.if_run.
    change (compute (Logic.full B.cp) t pins) with (flag (t CP =? 32767)).
    change (compute (band (Logic.opcode 4) (inv (rd Condition))) t pins) with
      (N.land (flag (t Op =? 4)) (1-t Condition)).
    rewrite E,(Records.valid_flag _ (bound _ (proj1 O) Condition)),Addresses.and_flag,
      !truth_flag. unfold enabled in K. rewrite K.
    destruct (t CP =? 32767);reflexivity.
  Qed.

  Lemma preserves snap a k ty h c dest v xs :
    Operands.stack snap v xs -> Operands.stack (save snap a k ty h c dest) v xs.
  Proof.
    intro G. revert v G. induction xs as [|x xs IH];intros v G;[exact I|].
    destruct G as [H [X Y0]]. split;[exact H|]. split;[|exact (IH _ Y0)].
    unfold save. now rewrite Snapshot.distinct by (left;discriminate).
  Qed.
  Definition opened rom mut snap s base vs n k ty c dest alt :=
    let h:=base+N.of_nat (length vs) in
    if s CP =? 32767 then trapped rom mut snap s (n+1) 9
    else
      let next:=save snap (s CP) k ty h c dest in
      exists t,path rom mut snap s (n+14) next t /\
        at_pc rom next t (body k c alt) base vs /\ t CP=s CP+1 /\ context s t.
  Lemma install rom mut snap s base vs n t c k ty dest alt :
    P.pending rom mut snap s base vs n t c Targets ->
    t Op=BlockStart.op k -> t Arity=flag (result ty) -> enabled k t=skip_body k ->
    t Data=Records.pair (Reader.pc dest) (Reader.pc alt) ->
    CodePort.valid rom dest -> CodePort.valid rom alt ->
    opened rom mut snap s base vs n k ty c dest alt.
  Proof.
    intros [T O S R G [K F] H V] E X A D Y0 Z.
    pose proof (target _ _ O S E A) as J. pose proof (proj1 G) as C0.
    unfold opened. rewrite <-H,<-C0. unfold M.row in J.
    destruct (N.eqb_spec (t CP) 32767) as [B0|B0].
    - exists (step t). split.
      + exact (join _ _ _ _ _ _ _ _ _ _ T (omit _ _ _ _ _ _ _ _ (pulse _ _ _ _ S eq_refl ltac:(discriminate)))).
      + M.fields J.
    - assert (B1:t CP<32767) by (pose proof (Records.control _ (proj1 O));lia).
      assert (U:launched (step t) (128+M.header Control) (t CP) Fetch) by
        (unfold launched;M.fields J).
      assert (Q:step t Data=label k ty (t SP) c dest).
      { rewrite J by (try discriminate;reflexivity).
        exact (encoding _ _ _ _ _ _ E X F D (Records.address _ _ Y0) (Records.address _ _ Z)). }
      destruct (M.write rom mut snap t Targets Control _ _ _ O S ltac:(M.free_state) B1 U Q)
        as [P0 [O0 S0]].
      set (u:=StackPort.result t).
      assert (C1:u CP=t CP+1).
      { change (step t CP=t CP+1). rewrite J by (try discriminate;reflexivity).
        change ((t CP+1) mod 32768=t CP+1). apply N.mod_small;lia. }
      assert (D1:u PC=Reader.pc (body k c alt)).
      { change (step t PC=Reader.pc (body k c alt)). rewrite J by (try discriminate;reflexivity).
        unfold body. destruct (skip_body k);[|exact F].
        change (field 32 32 (t Data)=Reader.pc alt). rewrite D.
        exact (proj2 (Records.split_pair _ _ (Records.address _ _ Y0) (Records.address _ _ Z))). }
      assert (Y1:u SP=t SP /\ context t u).
      { change (step t SP=t SP /\ context t (step t)). unfold context.
        destruct (skip_body k);M.fields J. }
      exists u. split;[exact (join _ _ _ _ _ _ _ _ _ _ T P0)|]. split.
      + constructor.
        * constructor;[exact O0|exact S0|lia|]. split;[|exact D1].
          unfold body. destruct (skip_body k);assumption.
        * now rewrite (proj1 Y1).
        * rewrite (proj1 Y1). now apply preserves.
      + split;[exact C1|exact (trans _ _ _ (core _ _ G) (proj2 Y1))].
  Qed.

  Definition tf ty := Tf [] (types ty).
  Definition again k ty es :=
    if loop k then [AI_basic (BI_loop (tf ty) es)] else [].
  Definition init k ty es other :=
    match k with
    | Plain=>[AI_basic (BI_block (tf ty) es)]
    | Repeat=>again k ty es
    | Test n=>[MemoryStep.const (VAL_int32 n);AI_basic (BI_if (tf ty) es other)]
    end.
  Definition chosen k (es other:list basic_instruction) := if taken k then es else other.
  Definition label_body k ty es other :=
    [AI_label (N.to_nat (flag (arity k ty))) (again k ty es) (to_e_list (chosen k es other))].
  Definition semantics k ty es other :=
    match k with
    | Test _ =>
        let mid:=[AI_basic (BI_block (tf ty) (chosen k es other))] in
        reduce_simple (init k ty es other) mid /\ reduce_simple mid (label_body k ty es other)
    | _ =>reduce_simple (init k ty es other) (label_body k ty es other)
    end.
  Lemma test n : Linear.raw (VAL_int32 n)=0 <-> n=Wasm_int.int_zero i32m.
  Proof.
    split;[|intros ->;reflexivity].
    intro E. change (WasmWord.raw false n=0) in E.
    pose proof (WasmWord.canonical false n) as G. rewrite E in G.
    change (VAL_int32 (Wasm_int.int_zero i32m)=VAL_int32 n) in G. now inversion G.
  Qed.
  Lemma plain ty es :
    reduce_simple [AI_basic (BI_block (tf ty) es)]
      [AI_label (N.to_nat (flag (result ty))) [] (to_e_list es)].
  Proof.
    exact (@rs_block [] es 0 (N.to_nat (flag (result ty))) [] (types ty)
      eq_refl eq_refl eq_refl ltac:(destruct ty;reflexivity)).
  Qed.
  Theorem reduces k ty es other : semantics k ty es other.
  Proof.
    destruct k as [| |n].
    - unfold semantics,label_body,arity. change (negb (loop Plain)) with true. rewrite andb_true_r. exact (plain ty es).
    - unfold semantics,label_body,arity. change (negb (loop Repeat)) with false. rewrite andb_false_r.
      exact (@rs_loop [] es 0 (length (types ty)) [] (types ty) eq_refl eq_refl eq_refl eq_refl).
    - split.
      + unfold chosen,taken. destruct (N.eqb_spec (Linear.raw (VAL_int32 n)) 0) as [E|E].
        * apply rs_if_false. now apply test.
        * apply rs_if_true. now rewrite <-test.
      + unfold label_body,arity. change (negb (loop (Test n))) with true.
        rewrite andb_true_r. exact (plain ty (chosen (Test n) es other)).
  Qed.
  Theorem execute_block rom mut snap s a base vs k ty b c dest alt :
    at_pc rom snap s a base (inputs k vs) -> Reader.byte a=Some (BlockStart.op k,b) ->
    Reader.byte b=Some (byte ty,c) -> CodePort.valid rom dest -> CodePort.valid rom alt ->
    map_entry snap a dest alt ->
    opened rom mut snap s base vs (cost k+14) k ty c dest alt.
  Proof.
    intros O E X D A H.
    destruct (begin_block rom mut snap _ _ _ _ _ _ _ _ _ _ O E X D A H)
      as [t [P0 [J [T [C0 B0]]]]]. exact (install _ _ _ _ _ _ _ _ _ _ _ _ _ P0 J T C0 B0 D A).
  Qed.
End OpenLabel.
