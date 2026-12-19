(* SPDX-License-Identifier: Apache-2.0 *)
(* Macro operation is phrased on placed instances and voltages indexed by
   physical component.  There is no sequencing of Boolean cells and no
   separate equation for wires which are shorted together. *)
From Sable Require Export RouteScene ClockPhases.
From Coq Require Import List Bool ZArith Uint63.
Import ListNotations CellLogic.
Module SwitchMacro.
  Import PlanRows SignalOrder RouteSeal ClockTree RouteScene.
  Local Open Scope uint63_scope.
  Local Opaque plan LibraryIndex.view_at PlacedLibrary.at_index.
  Definition net b:=WireLevels.read (nets b).
  Definition signals b vs:=map (net b) vs.
  Definition device b q vs r:=
    match PlacedLibrary.at_index (Format.tag r) with
    | None=>False
    | Some (_,v)=>CellSamples.actual (LeafSummary.silicon v) (Format.item r)
         (stored q) (signals b vs) end.
  Definition high b h:=
    let s:=net b h in
    s 0=false /\ s 1=true /\ s 2=true /\
    forall r a,placed b r a -> behavior (Format.item r)=Buffer ->
      marked (target r) -> level r s.
  Definition trace b q ps vs hs:=
    SignalTrace.drives ps (signals b vs) /\
    (forall r a,placed b r a -> device b q vs r) /\
    Forall2 (fun _ h=>high b h) vs hs.
  Section Floor.
    Context (b:floor) (B:RouteScene.read b).
    Lemma identity r a:placed b r a -> In r plan /\ (Format.tag r=?0)=false.
    Proof.
      intros [lo [hi [k [_ [_ [_ [G _]]]]]]].
      destruct (InstanceName.registered _ _ _ _ _ _ (table _ B) G) as [_ [I [K _]]].
      exact (conj I K).
    Qed.
    Lemma high_phase h:high b h <-> ClockPhases.driven (nets b) h true.
    Proof.
      split.
      - intros [G [V [C T]]]. split;[exact V|]. split;[exact C|].
        split;[exact G|]. intros r I F M. destruct (kind _ F) as [K E].
        destruct (location _ B r I K) as [a A]. exact (T r a A E M).
      - intros [V [C [G T]]]. split;[exact G|]. split;[exact V|].
        split;[exact C|]. intros r a A E M. destruct (identity _ _ A) as [I K].
        apply (T r I);[|exact M]. unfold ClockIndex.buffer. rewrite K,E. reflexivity.
    Qed.
    Lemma alias vs r:In r plan -> (Format.tag r=?0)=true ->
      WaveCircuit.alias (Format.item r) (signals b vs).
    Proof.
      intros I K. pose proof (RouteSeal.alias _ _ (directory _ B) I K) as E.
      unfold WaveCircuit.alias,signals. apply Forall_forall.
      intros s P. apply in_map_iff in P as [v [<- _]].
      exact (f_equal v E).
    Qed.
    Lemma low q ps vs:WireLevels.settles (nets b) q ps vs <->
      SignalTrace.drives ps (signals b vs) /\ forall r a,placed b r a -> device b q vs r.
    Proof.
      split.
      - intros [D R]. split;[exact D|]. intros r a A.
        destruct (identity _ _ A) as [I K]. pose proof (proj1 (Forall_forall _ _) R _ I) as H.
        cbv beta in H. unfold WaveCircuit.active in H. rewrite K in H. exact H.
      - intros [D R]. split;[exact D|]. apply Forall_forall. intros r I.
        unfold WaveCircuit.active. destruct (Format.tag r=?0) eqn:K.
        + exact (alias vs r I K).
        + destruct (location _ B _ I K) as [a A]. exact (R r a A).
    Qed.
    Lemma change {X Y:Set} (F G:X->Y->Prop) vs hs:
      Forall2 F vs hs -> (forall v h,In v vs -> F v h -> G v h) -> Forall2 G vs hs.
    Proof.
      induction 1 as [|v h vs hs H _ IH];intros A;constructor.
      - exact (A v h (or_introl eq_refl) H).
      - apply IH. intros x y I. exact (A x y (or_intror I)).
    Qed.
    Theorem refine q ps vs hs:trace b q ps vs hs <->
      ClockPhases.active (nets b) q ps vs hs.
    Proof.
      split.
      - intros [D [R T]]. pose proof (proj2 (low _ _ _) (conj D R)) as S.
        split;[exact S|]. refine (change _ _ _ _ T _). intros v h I P.
        exact (conj (ClockPhases.source_phase _ _ _ _ _ S I) (proj1 (high_phase _) P)).
      - intros [S T]. destruct (proj1 (low _ _ _) S) as [D R].
        split;[exact D|]. split;[exact R|].
        refine (change _ _ _ _ T _). intros v h _ [_ H]. exact (proj2 (high_phase _) H).
    Qed.
    Theorem total q ps:exists vs hs,trace b q ps vs hs.
    Proof.
      destruct (ClockPhases.both _ q ps (directory _ B)) as [vs [hs E]].
      exists vs,hs. exact (proj2 (refine _ _ _ _) E).
    Qed.
    Theorem samples q ps vs hs:trace b q ps vs hs ->
      SignalTrace.samples (signals b vs)=Sequential.stream PowerModel.circuit q ps.
    Proof.
      intro E. exact (WaveCircuit.sound _ _ _ (proj1 (proj1 (refine _ _ _ _) E))).
    Qed.
  End Floor.
End SwitchMacro.
