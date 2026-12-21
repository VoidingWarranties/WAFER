(* SPDX-License-Identifier: Apache-2.0 *)
(* Slot-address generation, local/global reads and writes, and tee.
   Locals live below the bottom of the current operand stack. *)
From WAFER Require Export ObjectPort BasicControl.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Retire.
Module VariableClock.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module P:=StackPut.
  Module M:=ObjectPort.
  Definition region (g:bool) := if g then Globals else Values.
  Definition slot (g:bool) (s:file) j := if g then j else s FP+j.
  Definition get_op (g:bool) := if g then 35 else 32.
  Definition set_op (g tee:bool) := if g then 36 else if tee then 34 else 33.
  Definition place g s j base := g=true \/ slot g s j<base.
  Definition updated g s snap j v :=
    M.written snap (region g) (slot g s j) (Linear.raw v).
  Lemma height s t : Pop.context s t -> t FP=s FP.
  Proof. intros [_ [H _]]. exact H. Qed.
  Lemma bounded s : backed s -> s SP<65536.
  Proof. intro B. exact (bound _ B SP). Qed.
  Lemma local_slot s j :
    s Aux=j -> s FP+j<65536 ->
    compute Logic.DecodeUnit.local_slot s pins=s FP+j.
  Proof.
    intros X H. change ((s FP+field 0 16 (s Aux)) mod 65536=s FP+j).
    rewrite NumWords.low,X. unfold clip. rewrite (N.mod_small j (modulus 16))
      by (change (j<65536);lia). now apply N.mod_small.
  Qed.
  Lemma get_launch s g j :
    ordinary s -> s State=number States.Dispatch -> s Op=get_op g -> s Aux=j ->
    slot g s j<2^32 -> (g=true \/ slot g s j<65536) ->
    launched (step s) (M.header (region g)) (slot g s j) Push /\
    step s SP=s SP /\ fixed s (step s).
  Proof.
    intros O S E X U LL. pose proof (M.dispatch _ _ O S E) as G.
    destruct g.
    - split;[unfold launched;M.fields G;exact X|]. split;[M.fields G|M.fixed_row G].
    - split;[|split;[M.fields G|M.fixed_row G]].
      unfold launched. M.fields G. apply (local_slot _ _ X). destruct LL;[discriminate|exact H].
  Qed.
  Theorem get rom mut snap s a base vs g j v b c :
    at_pc rom snap s a base vs -> Reader.byte a=Some (get_op g,b) ->
    Reader.u32 b=Some (j,c) -> place g s j base ->
    Snapshot.get snap (number (region g))
      (Snapshot.location snap (number (region g)) (slot g s j))=Some (Linear.raw v) ->
    exists es,LebRun.stream b c es /\
      P.retire rom mut snap s base vs (Prefix.cost es+14) c v.
  Proof.
    intros Q E X L R.
    destruct (P.index rom mut snap _ _ _ _ _ _ _ _ Q E ltac:(destruct g;reflexivity)
      ltac:(destruct g;reflexivity) X) as [es [u [F [[T O S D G K H V] [Y0 [A0 U]]]]]].
    assert (B0:slot g u j=slot g s j) by (unfold slot;now rewrite (height _ _ G)).
    assert (B1:g=true \/ slot g u j<65536) by
      (pose proof (bounded _ (proj1 O));unfold place in L;rewrite B0;destruct L;[now left|right;lia]).
    assert (B2:slot g u j<2^32) by (destruct g;[exact U|destruct B1;[discriminate|lia]]).
    destruct (get_launch u g j O S Y0 A0 B2 B1) as [J [N Z]].
    rewrite B0 in J.
    assert (A:M.entry snap (region g) (slot g s j) (Linear.raw v))
      by (split;[exact R|destruct g;exact (Operands.raw v)]).
    destruct (M.read rom mut snap _ _ (region g) _ _ _ O S ltac:(M.free_state)
      ltac:(destruct g;reflexivity) A J) as [W [I [A1 Y1]]].
    set (t:=StackPort.loaded u (Linear.raw v)).
    pose proof (Retire.trans _ _ _ Z (Retire.read u (Linear.raw v))) as K0.
    assert (P0:P.pending rom mut snap s base vs (Prefix.cost es+14) t c Push).
    { constructor.
      - exact (join _ _ _ _ _ _ _ _ _ _ T W).
      - exact I.
      - exact A1.
      - exact D.
      - exact (Pop.trans _ _ _ G (proj1 K0)).
      - exact (located _ _ _ _ K K0).
      - change (step u SP=base+N.of_nat (length vs)). now rewrite N.
      - change (Operands.stack snap (step u SP) vs). now rewrite N. }
    exists es. split;[exact F|].
    exact (P.retire_value _ _ _ _ _ _ _ _ _ _ _ v P0 ltac:(discriminate) eq_refl ltac:(discriminate)
      (P.pushed t A1) Y1).
  Qed.

  Definition send (g:bool) :=
    if g then Logic.Bus.write Globals Logic.Bus.idx 7 Logic.x Fetch
    else Logic.Bus.write Values (Logic.pad 16 Logic.DecodeUnit.local_slot) 7 Logic.x Fetch.
  Definition adjust tee :=
    if tee:bool then put SP (Logic.inc Logic.Bus.sp) else skip.
  Lemma set_dispatch s g tee :
    s State=number States.Dispatch -> s Op=set_op g tee ->
    Pop.prior s (Logic.encoded SetSlot) s.
  Proof.
    intros S E r. rewrite (Dispatch.engine _ _ S),E. destruct g,tee;reflexivity.
  Qed.
  Lemma set_row s g tee :
    ordinary s -> s State=number SetSlot -> s Op=set_op g tee ->
    (g=true -> tee=false) ->
    M.row s (execute (both (adjust tee) (send g)) s pins).
  Proof.
    intros O S E N r R D. rewrite (M.phase _ _ O S ltac:(M.free_state) r R D).
    change (Cycle.controller (number SetSlot)) with Logic.DecodeUnit.set_slot.
    unfold Logic.DecodeUnit.set_slot,execute,Logic.when_. rewrite !Cycle.both_run,!Cycle.if_run.
    change (truth (compute (Logic.opcode 34) s pins)) with (truth (flag (s Op =? 34))).
    change (truth (compute (Logic.opcode 36) s pins)) with (truth (flag (s Op =? 36))).
    rewrite E. destruct g,tee;try reflexivity. specialize (N eq_refl);discriminate.
  Qed.
  Lemma set_launch s g tee j :
    ordinary s -> s State=number SetSlot -> s Op=set_op g tee ->
    s Aux=j -> (g=true -> tee=false) ->
    (g=true \/ slot g s j<65536) -> s SP<65535 ->
    launched (step s) (128+M.header (region g)) (slot g s j) Fetch /\
    step s Data=s Data /\ step s SP=s SP+flag tee /\ fixed s (step s).
  Proof.
    intros O S E X U H V. pose proof (set_row _ _ _ O S E U) as A0.
    split.
    - unfold launched. destruct g;M.fields A0;[exact X|].
      apply (local_slot _ _ X). destruct H;[discriminate|exact H].
    - split;[destruct g;M.fields A0|]. split.
      + rewrite A0 by (try discriminate;reflexivity). destruct tee,g.
        * specialize (U eq_refl). discriminate.
        * change ((s SP+1) mod 65536=s SP+1). apply N.mod_small;lia.
        * exact (eq_sym (N.add_0_r _)).
        * exact (eq_sym (N.add_0_r _)).
      + destruct g,tee;M.fixed_row A0.
  Qed.
  Lemma preserved snap snap' base h vs :
    Operands.stack snap h vs -> h=base+N.of_nat (length vs) ->
    (forall a,base<=a -> Snapshot.get snap' 2 a=Snapshot.get snap 2 a) ->
    Operands.stack snap' h vs.
  Proof.
    revert h. induction vs as [|v vs IH];intros h F H K;[exact I|].
    cbn [length] in H. rewrite Nat2N.inj_succ in H.
    destruct F as [U [V L]]. split;[exact U|]. split;[rewrite K;[exact V|lia]|].
    exact (IH _ L ltac:(lia) K).
  Qed.

  Definition kept (tee:bool) (v:value) (vs:list value) := if tee then v::vs else vs.
  Definition post rom mut snap s base vs n b g tee j v :=
    exists t,path rom mut snap s n (updated g s snap j v) t /\
      at_pc rom (updated g s snap j v) t b base (kept tee v vs) /\ Pop.context s t.
  Theorem assign rom mut snap s a base vs g tee j v b c :
    at_pc rom snap s a base (v::vs) -> Reader.byte a=Some (set_op g tee,b) ->
    Reader.u32 b=Some (j,c) -> place g s j base ->
    (g=true -> tee=false /\ In j mut) ->
    exists es,LebRun.stream b c es /\
      post rom mut snap s base vs (Prefix.cost es+14+14) c g tee j v.
  Proof.
    intros Q E X L Y0.
    destruct (P.index rom mut snap _ _ _ _ _ _ _ _ Q E ltac:(destruct g,tee;reflexivity)
      ltac:(destruct g,tee;reflexivity) X) as [es [u [F [P0 [U [A0 B0]]]]]].
    pose proof (P.phase_is _ _ _ _ _ _ _ _ _ _ P0) as S0.
    destruct (BasicControl.consume _ _ _ _ _ _ _ _ _ _ _ _ _ P0 ltac:(discriminate)
      eq_refl ltac:(discriminate) (set_dispatch _ _ _ S0 U)
      ltac:(apply Retire.unchanged;intros;reflexivity))
      as [t [[T O S D G K H V] [R Z]]].
    assert (B1:slot g t j=slot g s j) by (unfold slot;now rewrite (height _ _ G)).
    pose proof (bounded _ (proj1 (Prefix.live _ _ _ (Retire.position _ _ _ _ _ _ Q)))) as HH.
    pose proof (Retire.height _ _ _ _ _ _ Q) as QH. cbn [length] in QH.
    rewrite Nat2N.inj_succ in QH.
    assert (A1:M.allowed mut (region g) (slot g s j)).
    { destruct g;[exact (proj2 (Y0 eq_refl))|].
      change (slot false s j<65535). destruct L;[discriminate|lia]. }
    assert (A2:g=true \/ slot g t j<65536).
    { rewrite B1. destruct L;[now left|right;lia]. }
    destruct (set_launch t g tee j O S ltac:(now rewrite (Z Op eq_refl))
      ltac:(now rewrite (Z Aux eq_refl)) ltac:(intro N;exact (proj1 (Y0 N))) A2 ltac:(lia))
      as [J [M0 [M1 M2]]].
    rewrite B1 in J. rewrite R in M0.
    destruct (M.write rom mut snap _ _ _ _ _ _ O S ltac:(M.free_state) A1 J M0) as [W [I A3]].
    pose proof (Retire.trans _ _ _ M2 (Retire.write t)) as K0.
    pose proof (Pop.trans _ _ _ G (proj1 K0)) as G0.
    exists es. split;[exact F|]. exists (StackPort.result t). split.
    - exact (join _ _ _ _ _ _ _ _ _ _ T W).
    - split;[|exact G0].
      assert (J0:StackPort.result t SP=t SP+flag tee) by exact M1.
      assert (J1:StackPort.result t SP=base+N.of_nat (length (kept tee v vs))).
      { rewrite J0. destruct tee;cbn [kept length flag];lia. }
      constructor.
      + constructor;[exact I|exact A3|now rewrite (proj1 G0)|exact (located _ _ _ _ K K0)].
      + exact J1.
      + refine (preserved snap _ base _ _ _ J1 _).
        * destruct tee.
          -- replace (StackPort.result t SP) with (s SP) by (unfold flag in J0;lia).
             exact (Retire.slots _ _ _ _ _ _ Q).
          -- replace (StackPort.result t SP) with (t SP) by (unfold flag in J0;lia). exact V.
        * intros i I0. unfold updated,M.written. apply Snapshot.distinct.
          destruct g;[left;discriminate|right]. change (slot false s j<>i).
          destruct L;[discriminate|lia].
  Qed.
End VariableClock.
