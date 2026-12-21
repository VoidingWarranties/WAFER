(* SPDX-License-Identifier: Apache-2.0 *)
(* Composition over clock edges. Each physical state variable may take
   either power-up value. Only the current primary inputs are constrained
   by the environment. Pin observations are pre-edge, D values are next Q. *)
From WAFER Require Export Boundary.
From Coq Require Import List Bool Lia.
Import ListNotations Processor Aig CellLogic Boundary.
Module Sequential.
  Local Open Scope uint63_scope.
  Definition stable d :=
    match behavior d with Passive => true | _ => negb (dest d =? 0) end.
  Definition low_fixed c :=
    (PArray.get (Powered.wiring c) 1 =? 0) && forallb stable (Powered.instructions c).
  Lemma grounded f ds (b:PArray.array bool) :
    PArray.get b 0 = false -> forallb stable ds = true ->
    PArray.get (fold_left (update concrete f) ds b) 0 = false.
  Proof.
    revert b. induction ds as [|d ds IH]; intros b B H; [exact B|].
    cbn [forallb] in H. apply andb_true_iff in H as [D T].
    apply IH; [|exact T].
    unfold stable in D. unfold update, write. destruct (behavior d); [exact B| | |].
    all: rewrite PArray.get_set_other; [exact B|intro E; rewrite E in D; discriminate].
  Qed.

  Definition values c q p := PArray.get (Powered.bench concrete (value (present q p)) c).
  Definition tick c q p : Valuation.t :=
    fun i => values c q p (PArray.get (Powered.wiring c) (Lit.lit i)).
  Definition pins c q p := map (values c q p) Powered.outputs.
  Definition correctness c :=
    forall base, Valuation.wf base -> Powered.evaluate base c = Cut.edge base.

  Lemma bit c q p : low_fixed c = true ->
    forall x, In x Powered.codes ->
      values c q p (PArray.get (Powered.wiring c) x) =
      value (frame (tick c q p) zero) x.
  Proof.
    unfold low_fixed. rewrite andb_true_iff,Uint63.eqb_spec. intros [L H] x X.
    pose proof (proj1 (forallb_forall _ _) codes_ok x X) as V.
    rewrite orb_true_iff,Uint63.eqb_spec,!andb_true_iff in V.
    destruct V as [-> | [[A B] E]].
    - rewrite L. change (values c q p 0 = false).
      unfold values, Powered.bench. apply grounded; [rewrite PArray.get_make; reflexivity|exact H].
    - unfold value, Lit.interp. rewrite E. unfold Var.interp,frame.
      assert (P : (Lit.blit x =? 0) = false /\ (Lit.blit x =? 1) = false).
      { split; destruct (Lit.blit x =? _) eqn:R; try reflexivity;
          apply Uint63.eqb_spec in R; rewrite R in A; discriminate. }
      rewrite (proj1 P),(proj2 P),B. unfold tick. now rewrite Lit.lit_blit.
  Qed.
  Lemma count_codes : List.length Powered.codes = 623%nat.
  Proof. unfold Powered.codes. rewrite map_length. exact (proj1 Pins.pin_count). Qed.
  Local Opaque Powered.codes Cut.edge rule_step saved visible.
  Theorem preserved c q s p :
    low_fixed c = true -> correctness c -> related q s ->
    related (tick c q p) (rule_step s p) /\ pins c q p = visible (rule_step s p).
  Proof.
    intros L C H.
    pose proof (C (present q p) (frame_wf _ _)) as E.
    rewrite (bridge q s p H) in E.
    unfold Powered.evaluate, Powered.run, Powered.endpoints in E.
    rewrite map_app,map_map in E.
    change (map (fun x => values c q p (PArray.get (Powered.wiring c) x)) Powered.codes ++
              pins c q p = saved (rule_step s p) ++ visible (rule_step s p))%list in E.
    assert (M : map (fun x => values c q p (PArray.get (Powered.wiring c) x)) Powered.codes =
                   view (tick c q p)).
    { unfold view. apply map_ext_in. exact (bit c q p L). }
    rewrite M in E. unfold related.
    assert (K : List.length (view (tick c q p)) = List.length (saved (rule_step s p))).
    { rewrite state_length. unfold view. rewrite map_length.
      exact count_codes. }
    destruct (split_same _ _ _ _ K E) as [D O]. split; [symmetry|]; assumption.
  Qed.

  Definition cleared : bank := ContextEnv.(create) (V:=R)
    (fun r => Bits.of_N (width r) 0).
  Local Transparent saved.
  Lemma reset_state s (p:Processor.inputs) : Bits.single (p RstN) = false ->
    saved (rule_step s p) = saved cleared.
  Proof.
    intros L.
    unfold saved. rewrite !flat_map_concat_map. f_equal.
    apply map_ext_in. intros r I. unfold bits_of, cleared. rewrite getenv_create.
    now rewrite (zero_reset _ _ _ L (Combinational.physical _ I)).
  Qed.
  Theorem reset c q (p:Processor.inputs) :
    low_fixed c = true -> correctness c -> Bits.single (p RstN) = false ->
    related (tick c q p) cleared.
  Proof.
    intros G C R. pose proof (proj1 (preserved c q _ p G C (saved_frame q zero))) as K.
    unfold related in *. now rewrite (reset_state _ _ R) in K.
  Qed.
  Fixpoint stream c q (ps:list Processor.inputs) :=
    match ps with
    | [] => []
    | p::ps =>
      let q' := tick c q p in
      (view q' ++ pins c q p)%list :: stream c q' ps
    end.
  Local Opaque tick gate_step saved.
  Theorem traces c q s ps :
    low_fixed c = true -> correctness c -> related q s ->
    stream c q ps = map Cut.sample (Processor.trace gate_step (lower_r s) ps).
  Proof.
    intros G C R. rewrite trace_compilation, map_map.
    revert q s R. induction ps as [|p ps IH]; intros q s R; [reflexivity|].
    destruct (preserved _ _ _ p G C R) as [K E].
    cbn [stream trace map]. rewrite sample_ok,E,(IH _ _ K).
    unfold related in K. now rewrite K.
  Qed.
  Theorem after_reset c q (p:Processor.inputs) ps :
    low_fixed c = true -> correctness c -> Bits.single (p RstN) = false ->
    stream c (tick c q p) ps =
      map Cut.sample (Processor.trace gate_step (lower_r cleared) ps).
  Proof. intros G C R. exact (traces _ _ _ _ G C (reset _ _ _ G C R)). Qed.
End Sequential.
