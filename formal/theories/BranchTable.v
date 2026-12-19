(* SPDX-License-Identifier: Apache-2.0 *)
(* Only the selected prefix of a branch table is fetched. Entries may
   use any valid, including non-minimal, unsigned LEB representation. *)
From Sable Require Export BranchPrefix.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Retire BranchPrefix.
Module BranchTable.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Lemma length_pc a b es :
    LebRun.stream a b es -> Reader.pc b=Reader.pc a+N.of_nat (length es).
  Proof.
    intro H. induction H as [c|a b c v es E _ IH];[now rewrite N.add_0_r|].
    cbn [length]. rewrite Nat2N.inj_succ,IH.
    destruct a as [pc [|x xs]];[discriminate|]. cbn [Reader.byte Reader.rest] in E.
    destruct (x <? 256);[|discriminate]. inversion E;subst. cbn [Reader.pc]. lia.
  Qed.
  Lemma bounds a b es n :
    LebRun.stream a b es -> Reader.u32 a=Some (n,b) -> (1<=length es<=5)%nat.
  Proof.
    intros S E. pose proof (length_pc _ _ _ S) as K.
    pose proof (proj1 (Prefix.u32 _ _ _ E)) as U. unfold Reader.leb,Reader.bind in U.
    change (N.to_nat ((32+6)/7)) with 5%nat in U.
    destruct (Reader.groups false 5 a) as [[z c]|] eqn:G;[|discriminate].
    unfold Reader.check in U. destruct (Reader.bounded false 32 z);[|discriminate].
    inversion U;subst. pose proof (Reader.groups_length _ _ _ _ _ G). lia.
  Qed.
  Lemma digit rom mut snap s base vs n u a x b :
    P.pending rom mut snap s base vs n u a Pick -> u Op=14 ->
    Reader.u32 a=Some (x,b) ->
    exists k t,(26<=k<=82)%nat /\
      P.pending rom mut snap s base vs (n+k) t b CaseIndex /\
      t Aux=u Aux /\ t Op=14 /\ field 0 32 (t Y)=x.
  Proof.
    intros Q E X. pose proof (P.phase_is _ _ _ _ _ _ _ _ _ _ Q) as S.
    pose proof (P.normal _ _ _ _ _ _ _ _ _ _ Q) as O.
    pose proof (M.phase _ _ O S ltac:(M.free_state)) as J.
    assert (A:step u State=number Leb /\ step u Groups=0 /\ step u LebReturn=number CaseIndex /\
      step u Op=u Op /\ step u Aux=u Aux) by (M.fields J).
    destruct A as [D [G [R [Y0 B0]]]].
    assert (K:stable u (step u)) by (stable_row J).
    destruct (M.single rom mut snap _ _ O S ltac:(M.free_state)) as [T W].
    pose proof (located _ _ _ _ (P.position _ _ _ _ _ _ _ _ _ _ Q)
      (conj (Pop.basic _ _ (proj1 K)) (proj2 K))) as C0.
    destruct (Prefix.u32 _ _ _ X) as [X0 [L V]].
    destruct (LebRun.decode rom mut snap _ _ b (Z.of_N x) W D G C0
      ltac:(rewrite Y0,E;exact X0)) as [es [t [F [H [O0 [S0 [P0 [K0 [Z [U0 A0]]]]]]]]]].
    exists (1+(14*length es+11))%nat,t. split;[pose proof (bounds _ _ _ _ F X);lia|].
    rewrite R in S0,A0. rewrite Y0,E in P0.
    split.
    - exact (advance _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q (join _ _ _ _ _ _ _ _ _ _ T
        (omit _ _ _ _ _ _ _ _ H)) O0 S0 Z (CodePort.trans _ _ _ (proj1 K) K0)).
    - split;[exact (eq_trans A0 B0)|]. split;[exact P0|].
      rewrite U0,LebDigits.repr_nat by lia. apply Records.small,L.
  Qed.

  Lemma choose rom mut snap s base vs n u b x :
    P.pending rom mut snap s base vs n u b CaseIndex ->
    field 0 32 (u Y)=x ->
    P.pending rom mut snap s base vs (n+1) (step u) b (if u Aux =? 0 then Branch else Pick) /\
    step u Aux=(if u Aux =? 0 then x else u Aux-1) /\ step u Op=u Op.
  Proof.
    intros Q X. pose proof (P.phase_is _ _ _ _ _ _ _ _ _ _ Q) as S.
    pose proof (P.normal _ _ _ _ _ _ _ _ _ _ Q) as O.
    pose proof (M.phase _ _ O S ltac:(M.free_state)) as J.
    assert (T:M.row u (execute
      (if u Aux =? 0 then both (put Aux (Logic.bits_lo 32 Logic.y)) (Logic.goto Branch)
       else both (put Aux (Logic.dec B.idx)) (Logic.goto Pick)) u pins)).
    { intros r R D. rewrite J by assumption.
      change (Cycle.controller (number CaseIndex)) with
        (either (Logic.is B.idx 0)
          (both (put Aux (Logic.bits_lo 32 Logic.y)) (Logic.goto Branch))
          (both (put Aux (Logic.dec B.idx)) (Logic.goto Pick))).
      unfold execute. rewrite Cycle.if_run.
      change (truth (compute (Logic.is B.idx 0) u pins)) with (truth (flag (u Aux =? 0))).
      rewrite truth_flag. now destruct (u Aux =? 0). }
    destruct (N.eqb_spec (u Aux) 0) as [L|L];split;
      try (apply (once _ _ _ _ _ _ _ _ _ _ _ Q ltac:(M.free_state));[M.fields T|stable_row T]).
    - split;rewrite T by (try discriminate;reflexivity);[exact X|reflexivity].
    - split;rewrite T by (try discriminate;reflexivity);[|reflexivity].
      exact (Records.dec 32 _ 1 (bound _ (proj1 O) Aux) ltac:(lia)).
  Qed.
  Lemma nonzero a x b : Reader.u32 a=Some (x,b) -> Reader.pc b<>0.
  Proof.
    intro E. destruct (Prefix.u32 _ _ _ E) as [H _].
    pose proof (Reader.leb_width _ _ _ _ _ H). lia.
  Qed.
  Definition targets (js:list nat) := Reader.many (length js) Reader.u32.
  Lemma run js i j rom mut snap s base vs n u a b :
    P.pending rom mut snap s base vs n u a Pick -> u Op=14 -> u Aux=N.of_nat i ->
    targets js a=Some (map N.of_nat js,b) -> nth_error js i=Some j ->
    exists k t c,(27*S i<=k<=83*S i)%nat /\
      P.pending rom mut snap s base vs (n+k) t c Branch /\ t Aux=N.of_nat j /\ Reader.pc c<>0.
  Proof.
    revert n u a js. induction i as [|i IH];intros n u a [|z js] Q E L X H;
      try discriminate.
    all: unfold targets in X;cbn [length Reader.many map] in X;unfold Reader.bind in X;
      destruct (Reader.u32 a) as [[y d]|] eqn:D;[|discriminate];
      destruct (Reader.many (length js) Reader.u32 d) as [[ys e]|] eqn:G;[|discriminate];
      inversion X;subst y ys e;
      destruct (digit _ _ _ _ _ _ _ _ _ _ _ Q E D) as [k [t [T [V [A0 [O Y0]]]]]];
      destruct (choose _ _ _ _ _ _ _ _ _ _ V Y0) as [P0 [J K]];
      rewrite A0,L in P0,J.
    - inversion H;subst. exists (k+1)%nat,(step t),d. split;[lia|].
      rewrite Nat.add_assoc. exact (conj P0 (conj J (nonzero _ _ _ D))).
    - rewrite Nat2N.inj_succ in J,P0.
      assert (N:N.succ (N.of_nat i) =? 0=false) by (apply N.eqb_neq;lia).
      rewrite N in J,P0.
      destruct (IH (n+k+1)%nat (step t) d js P0 ltac:(now rewrite K)
        ltac:(lia) G H) as [m [v [c [B0 [M0 Z]]]]].
      exists (k+1+m)%nat,v,c. split;[lia|]. now rewrite !Nat.add_assoc.
  Qed.

  Definition index (js:list nat) n := Nat.min (Wasm_int.nat_of_uint i32m n) (length js).
  Definition pick (js:list nat) n d := nth (Wasm_int.nat_of_uint i32m n) js d.
  Lemma number_index js n :
    N.min (selector n) (N.of_nat (length js))=N.of_nat (index js n).
  Proof.
    assert (E:N.to_nat (selector n)=Wasm_int.nat_of_uint i32m n).
    { change (N.to_nat (Z.to_N (WasmWord.W32.unsigned n))=Z.to_nat (WasmWord.W32.unsigned n)).
      apply Z_N_nat. }
    apply N2Nat.inj. now rewrite N2Nat.inj_min,!Nat2N.id,E.
  Qed.
  Lemma select js n d :
    nth_error (js++[d]) (index js n)=Some (pick js n d) /\
    reduce_simple [MemoryStep.const (VAL_int32 n);AI_basic (BI_br_table js d)]
      [AI_basic (BI_br (pick js n d))].
  Proof.
    unfold index,pick. destruct (Nat.lt_ge_cases (Wasm_int.nat_of_uint i32m n) (length js)) as [L|L].
    - destruct (nth_error js (Wasm_int.nat_of_uint i32m n)) as [j|] eqn:E.
      + rewrite (@nth_error_nth nat _ _ _ d E),Nat.min_l by lia.
        split;[now rewrite nth_error_app1 by lia|].
        apply rs_br_table;[apply (ssrbool.introT ssrnat.ltP);exact L|exact E].
      + apply nth_error_None in E. lia.
    - rewrite Nat.min_r,nth_overflow by lia. split.
      + rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag.
      + apply rs_br_table_length. apply (ssrbool.introT ssrnat.leP);exact L.
  Qed.
  Theorem dispatch rom mut snap s a base vs js b c n d e :
    at_pc rom snap s a base (VAL_int32 n::vs) -> Reader.byte a=Some (14,b) ->
    Reader.u32 b=Some (N.of_nat (length js),c) ->
    targets (js++[d]) c=Some (map N.of_nat (js++[d]),e) ->
    reduce_simple [MemoryStep.const (VAL_int32 n);AI_basic (BI_br_table js d)]
      [AI_basic (BI_br (pick js n d))] /\
    exists m t z,(55+27*S (index js n)<=m<=111+83*S (index js n))%nat /\
      P.pending rom mut snap s base vs m t z Branch /\ t Aux=N.of_nat (pick js n d) /\ Reader.pc z<>0.
  Proof.
    intros A E X U. destruct (select js n d) as [D R]. split;[exact R|].
    destruct (table rom mut snap _ _ _ _ _ _ _ _ A E X) as [es [u [K [Q [F H]]]]].
    rewrite number_index in H. pose proof (bounds _ _ _ _ K X) as L.
    destruct (run _ _ _ _ _ _ _ _ _ _ _ _ _ Q F H U D) as [m [t [z [V [G J]]]]].
    exists (Prefix.cost es+14+1+m)%nat,t,z. split;[unfold Prefix.cost;lia|auto].
  Qed.
End BranchTable.
