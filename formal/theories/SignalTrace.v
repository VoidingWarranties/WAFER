(* SPDX-License-Identifier: Apache-2.0 *)
(* The boundary drives only supplies, the clock and the external pins.
   Each local register trace sees the preceding sample of its own D wire.
   No ordering of the devices is part of the waveform specification. *)
From Sable Require Export PlanRows CellSamples Routed.
From Coq Require Import List Bool Lia Uint63.
Import ListNotations CellLogic.
Module SignalTrace.
  Import PowerModel PlanRows SignalOrder CellSamples.
  Local Open Scope uint63_scope.
  Definition sensor (q:Valuation.t) p:=Aig.value (Boundary.present q p).
  Definition boundary p s:=
    fixed s /\ Forall (satisfies (sensor Boundary.zero p) s) Powered.inputs.
  Definition drives ps ss:=Forall2 boundary ps ss.
  Definition logical q ps ss:=drives ps ss /\
    Forall (fun r=>digital (Format.item r) (stored q) ss) plan.
  Definition samples ss:=map (fun (s:levels)=>map s (Powered.endpoints circuit)) ss.
  Lemma external q p s:
    Forall (satisfies (sensor Boundary.zero p) s) Powered.inputs <->
    Forall (satisfies (sensor q p) s) Powered.inputs.
  Proof.
    assert (H:forall d,In d Powered.inputs ->
              sensor Boundary.zero p (slot d)=sensor q p (slot d)).
    { intros d. unfold Powered.inputs. cbn [In].
      intro H. repeat (destruct H as [<-|H];[reflexivity|]). contradiction. }
    rewrite !Forall_forall. split;intros F d D;specialize (F d D);
      unfold satisfies in *;now rewrite ?(H d D) in *.
  Qed.
  Lemma empty d q:digital d q [].
  Proof. unfold digital. destruct (behavior d);constructor. Qed.
  Lemma local_step d (q q' f s:levels) ss:
    (behavior d=Rising -> f (slot d)=q (slot d)) ->
    (behavior d=Rising -> q' (slot d)=data d s) ->
    (digital d q (s::ss) <-> satisfies f s d /\ digital d q' ss).
  Proof.
    intros H K. unfold digital. destruct (behavior d) eqn:E.
    3:{ cbn [register]. unfold satisfies. rewrite E,H,K by reflexivity. tauto. }
    all: unfold satisfies;rewrite E,Forall_cons_iff;tauto.
  Qed.
  Lemma local_head d (q f s:levels) ss:
    (behavior d=Rising -> f (slot d)=q (slot d)) ->
    digital d q (s::ss) -> satisfies f s d.
  Proof.
    intro E. intro H. exact (proj1 (proj1 (local_step d q (fun _=>data d s) f s ss E (fun _=>eq_refl)) H)).
  Qed.
  Local Opaque plan circuit Powered.inputs.
  Lemma at_head q p s:
    equilibrium circuit (sensor q p) s <->
    boundary p s /\ Forall (fun r=>satisfies (sensor q p) s (Format.item r)) plan.
  Proof.
    unfold equilibrium,boundary,Powered.instructions.
    rewrite Forall_app,<-running,Forall_map,(external q). tauto.
  Qed.
  Lemma present q p r:In r plan -> behavior (Format.item r)=Rising ->
    sensor q p (slot (Format.item r))=stored q (slot (Format.item r)).
  Proof. intros I E. exact (proj1 (state _ I E) q p). Qed.
  Lemma unique q p s:equilibrium circuit (sensor q p) s ->
    observed circuit (Sequential.values circuit q p) s.
  Proof. exact (proj2 (SignalOrder.ordered _ PlanRows.ordered (sensor q p)) s). Qed.
  Lemma first q p ps s ss:logical q (p::ps) (s::ss) ->
    equilibrium circuit (sensor q p) s.
  Proof.
    intros [B R]. apply at_head. split.
    - inversion B;assumption.
    - apply Forall_forall. intros r I. apply Forall_forall with (x:=r) in R;[|exact I].
      exact (local_head _ _ _ _ _ (present q p r I) R).
  Qed.
  Lemma capture q p s r:
    equilibrium circuit (sensor q p) s -> In r plan ->
    behavior (Format.item r)=Rising ->
    stored (Sequential.tick circuit q p) (slot (Format.item r))=data (Format.item r) s.
  Proof.
    intros E I B. destruct (state _ I B) as [_ [W A]]. rewrite W.
    assert (T:In (Format.item r) (Powered.instructions circuit)).
    { unfold Powered.instructions. apply in_or_app. right. rewrite <- running. now apply in_map. }
    exact (proj2 (proj2 (unique _ _ _ E) _ T) _ A).
  Qed.
  Lemma step q p ps s ss:
    logical q (p::ps) (s::ss) <->
    equilibrium circuit (sensor q p) s /\ logical (Sequential.tick circuit q p) ps ss.
  Proof.
    split.
    - intro H. pose proof (first _ _ _ _ _ H) as E. split;[exact E|].
      destruct H as [B T]. split;[inversion B;assumption|].
      apply Forall_forall. intros r I. apply Forall_forall with (x:=r) in T;[|exact I].
      exact (proj2 (proj1 (local_step _ _ _ _ _ _ (present q p r I)
        (capture _ _ _ r E I)) T)).
    - intros [E [B T]]. destruct (proj1 (at_head _ _ _) E) as [F R].
      split;[now constructor|]. apply Forall_forall. intros r I.
      apply Forall_forall with (x:=r) in T;[|exact I].
      apply Forall_forall with (x:=r) in R;[|exact I].
      exact (proj2 (local_step _ _ _ _ _ _ (present q p r I)
        (capture _ _ _ r E I)) (conj R T)).
  Qed.
  Lemma length_ok ps ss:drives ps ss -> length ps=length ss.
  Proof. intro H. induction H;[reflexivity|]. cbn [length]. now f_equal. Qed.
  Lemma observation q p s:
    equilibrium circuit (sensor q p) s ->
    map s (Powered.endpoints circuit)=
      (Boundary.view (Sequential.tick circuit q p) ++ Sequential.pins circuit q p)%list.
  Proof.
    intro E.
    transitivity (map (Sequential.values circuit q p) (Powered.endpoints circuit)).
    { symmetry. apply map_ext_in. exact (proj1 (unique q p s E)). }
    unfold Powered.endpoints,Boundary.view,Sequential.pins.
    rewrite map_app,map_map. apply f_equal2;[|reflexivity].
    apply map_ext_in. exact (Sequential.bit _ q p Routed.ground).
  Qed.
  Theorem deterministic q ps ss:logical q ps ss ->
    samples ss=Sequential.stream circuit q ps.
  Proof.
    revert q ss. induction ps as [|p ps IH];intros q [|s ss] H.
    - reflexivity.
    - pose proof (length_ok _ _ (proj1 H)) as N;discriminate N.
    - pose proof (length_ok _ _ (proj1 H)) as N;discriminate N.
    - destruct (proj1 (step _ _ _ _ _) H) as [E T].
      cbn [Sequential.stream samples map].
      exact (f_equal2 (@cons _) (observation _ _ _ E) (IH _ _ T)).
  Qed.
  Theorem total q ps:exists ss,logical q ps ss.
  Proof.
    revert q. induction ps as [|p ps IH];intro q.
    - exists []. split;[constructor|]. apply Forall_forall. intros r _. apply empty.
    - destruct (IH (Sequential.tick circuit q p)) as [ss T].
      exists (solution circuit (sensor q p)::ss). apply step.
      exact (conj (proj1 (SignalOrder.ordered _ PlanRows.ordered _)) T).
  Qed.
End SignalTrace.
