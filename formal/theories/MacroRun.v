(* SPDX-License-Identifier: Apache-2.0 *)
(* A whole physical interval. Stitched intervals admit a single trace
   carrying the charge of each storage cell through all command boundaries. *)
From WAFER Require Export CutState MacroHistory.
From Coq Require Import List Bool ZArith Uint63.
Import ListNotations.
Module MacroRun.
  Import PadSample PowerModel WireLevels.
  Local Opaque circuit PlanRows.plan Sequential.tick.
  Definition traffic:=list (Processor.inputs*Peripheral.lanes).
  Definition interval b R q ps (h:traffic) u:=
    exists vs hs ys,
      SwitchMacro.trace b q ps vs hs /\
      Forall2 (input b R) ps vs /\
      Forall2 (output b R) vs ys /\
      h=combine ps ys /\
      agrees u (CutState.last b q vs).
  Lemma unchanged b q q' ps vs hs:agrees q q' ->
    SwitchMacro.trace b q ps vs hs -> SwitchMacro.trace b q' ps vs hs.
  Proof.
    intros E [D [T H]]. split;[exact D|]. split;[|exact H].
    intros r a A. specialize (T _ _ A). unfold SwitchMacro.device in T |- *.
    destruct (PlacedLibrary.at_index _) as [[m v]|];[|exact T].
    unfold CellSamples.actual,PlanRows.stored in T |- *. now rewrite <-E.
  Qed.
  Lemma valid_from b R q q' ps h u:agrees q q' ->
    interval b R q ps h u -> interval b R q' ps h u.
  Proof.
    intros E [vs [hs [ys [S [I [O [T A]]]]]]].
    exists vs,hs,ys. split;[exact (unchanged _ _ _ _ _ _ E S)|].
    split;[exact I|]. split;[exact O|]. split;[exact T|].
    destruct vs as [|v vs];[intro i;exact (eq_trans (A i) (E i))|exact A].
  Qed.
  Lemma append_circuit c q ps rs:
    GateDialogue.history c q (ps++rs)=
      GateDialogue.history c q ps++GateDialogue.history c (fold_left (Sequential.tick c) ps q) rs.
  Proof.
    unfold GateDialogue.history. revert q.
    induction ps as [|p ps IH];intro q;[reflexivity|].
    cbn [app Sequential.stream combine map fold_left]. rewrite IH. reflexivity.
  Qed.
  Lemma append q ps rs:
    GateDialogue.history circuit q (ps++rs)=
      GateDialogue.history circuit q ps++GateDialogue.history circuit (CutState.after q ps) rs.
  Proof. exact (append_circuit circuit q ps rs). Qed.
  Section Scene.
    Context (b:RouteScene.floor) (R:Contact.piece->Contact.piece->Prop).
    Hypothesis B:RouteScene.read b.
    Hypothesis H:Connectivity.interpretation R.
    Theorem exact_interval q ps h u:
      interval b R q ps h u <->
      h=GateDialogue.history circuit q ps /\ agrees u (CutState.after q ps).
    Proof.
      split.
      - intros [vs [hs [ys [S [_ [O [-> E]]]]]]]. split.
        + unfold GateDialogue.history. rewrite <-(observe _ _ _ _ _ B S).
          exact (f_equal (combine ps) (eq_sym (proj1 (receive _ B _ H _ _) O))).
        + intro i. exact (eq_trans (E i) (eq_sym (CutState.recover _ _ _ _ _ B S i))).
      - intros [-> A]. destruct (SwitchMacro.total _ B q ps) as [vs [hs S]].
        exists vs,hs,(map (bus b) vs).
        split;[exact S|]. split;[exact (feed _ B _ H _ _ (proj1 S))|].
        split;[exact (proj2 (receive _ B _ H _ _) eq_refl)|]. split.
        + unfold GateDialogue.history. now rewrite (observe _ _ _ _ _ B S).
        + intro i. exact (eq_trans (A i) (CutState.recover _ _ _ _ _ B S i)).
    Qed.
    Theorem join q ps h u rs k y:
      interval b R q ps h u -> interval b R u rs k y ->
      interval b R q (ps++rs) (h++k) y.
    Proof.
      intros T U. destruct (proj1 (exact_interval _ _ _ _) T) as [-> E].
      destruct (proj1 (exact_interval _ _ _ _) (valid_from _ _ _ _ _ _ _ E U)) as [-> F].
      apply exact_interval. split;[symmetry;apply append|].
      unfold CutState.after. rewrite fold_left_app. exact F.
    Qed.
  End Scene.
End MacroRun.
