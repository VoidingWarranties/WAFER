(* SPDX-License-Identifier: Apache-2.0 *)
(* Decode the last twenty-four bits of the physical trace. The processor
   state, including all mapped cut points, is invisible to the responder. *)
From WAFER Require Export Closed Sequential.
From Coq Require Import List Bool NArith Lia.
Import ListNotations Processor.
Module GateDialogue.
  Local Open Scope N_scope.
  Fixpoint number (xs:list bool) :=
    match xs with [] => 0 | b::bs => (if b then 1 else 0) + 2*number bs end.
  Definition byte xs := number (firstn 8 xs).
  Definition decode xs :=
    let ps := skipn 623 xs in (byte ps,byte (skipn 8 ps),byte (skipn 16 ps)).
  Lemma skip {T:Type} (xs ys:list T) : skipn (List.length xs) (xs++ys) = ys.
  Proof. induction xs; cbn; auto. Qed.
  Lemma visible s :
    decode (Cut.sample (lower_r s)) = PhysicalState.outputs (Mirror.saved s).
  Proof.
    rewrite Boundary.sample_ok. unfold decode.
    rewrite <-(Boundary.state_length s),skip. reflexivity.
  Qed.
  Definition history c q ps :=
    combine ps (map decode (Sequential.stream c q ps)).
  Local Opaque Sequential.stream Sequential.tick rule_step gate_step.
  Theorem interaction c q s ps :
    Sequential.low_fixed c = true -> Sequential.correctness c -> Boundary.related q s ->
    history c q ps = Closed.history s ps.
  Proof.
    intros G E R. unfold history,Closed.history.
    rewrite (Sequential.traces _ _ _ _ G E R),trace_compilation,!map_map.
    apply f_equal. apply map_ext. intro t. apply visible.
  Qed.
  Theorem reset c q (p:inputs) ps :
    Sequential.low_fixed c = true -> Sequential.correctness c -> Bits.single (p RstN) = false ->
    history c (Sequential.tick c q p) ps = Closed.history Sequential.cleared ps.
  Proof. intros G E R. exact (interaction c _ _ ps G E (Sequential.reset _ _ _ G E R)). Qed.
  Example cold : PhysicalState.project Sequential.cleared = PhysicalState.empty.
  Proof. reflexivity. Qed.
  Definition exact {M} (io:Peripheral.port M) fuel m l z c :=
    forall (q:Valuation.t) (p:inputs), Bits.single (p RstN) = false ->
    let h := history c (Sequential.tick c q p) in
    (forall ps w, Closed.conversation io m l (h ps) w -> w = z) /\
    (forall delays, Closed.conversation io m l
      (h (Closed.drive io fuel delays m l PhysicalState.empty)) z).
  Theorem executable {M} (io:Peripheral.port M) fuel m l z c :
    Sequential.low_fixed c = true -> Sequential.correctness c ->
    Closed.run io fuel m l PhysicalState.empty = Some z ->
    exact io fuel m l z c.
  Proof.
    intros G E H q p R h. unfold h.
    destruct (Closed.exact_run _ _ _ _ _ _ _ H cold) as [U D].
    split.
    - intros ps w. rewrite (reset c q p ps G E R). apply U.
    - intros ds. rewrite (reset c q p _ G E R). apply D.
  Qed.
End GateDialogue.
