(* SPDX-License-Identifier: Apache-2.0 *)
(* Read all next register values at the D pins in a physical sample.
   Unused cut slots read the ground net. Equality is pointwise, also
   for an empty trace, so no functional extensionality is required. *)
From Sable Require Export SwitchMacro.
From Coq Require Import List Bool Uint63.
Import ListNotations CellLogic.
Module CutState.
  Import PowerModel SignalOrder SignalTrace PlanRows WireLevels.
  Local Open Scope uint63_scope.
  Local Opaque circuit plan.
  Definition encoded d (x y:levels):=behavior d=Rising ->
    x (nth 1 (args d) 0)=y (nth 1 (args d) 0).
  Lemma project ds (x y:levels) a:
    (forall i,x (PArray.get a i)=y (PArray.get a i)) ->
    Forall (fun d=>encoded d x y) ds ->
    forall i,x (PArray.get (fold_left Powered.dport ds a) i)=
             y (PArray.get (fold_left Powered.dport ds a) i).
  Proof.
    intros P F. revert a P. induction F as [|d ds E _ IH];intros a P;[exact P|].
    cbn [fold_left]. apply IH. intro i. unfold Powered.dport.
    destruct (behavior d) eqn:B;[apply P|apply P| |apply P].
    destruct (RouteIndex.changed a i (slot d) (nth 1 (args d) 0)) as [K|K];
      rewrite K;[exact (E B)|apply P].
  Qed.
  Definition capture (_:Valuation.t) (s:levels):Valuation.t:=
    fun i=>s (PArray.get (Powered.wiring circuit) (Lit.lit i)).
  Lemma at_edge q p s:equilibrium circuit (sensor q p) s ->
    agrees (Sequential.tick circuit q p) (capture q s).
  Proof.
    intro E. pose proof (SignalTrace.unique _ _ _ E) as H.
    assert (A:Forall (fun d=>encoded d (Sequential.values circuit q p) s) (Powered.cells circuit)).
    { apply Forall_forall. intros d I B. pose proof I as M.
      rewrite <-running in M. destruct (proj1 (in_map_iff Format.item plan d) M) as [r [F M1]]. subst d.
      assert (T:In (Format.item r) (Powered.instructions circuit)).
      { exact (in_or_app Powered.inputs _ _ (or_intror I)). }
      exact (proj2 (proj2 H _ T) _ (proj2 (proj2 (state _ M1 B)))). }
    assert (G:forall i,Sequential.values circuit q p (PArray.get (PArray.make 1285 0) i)=
                       s (PArray.get (PArray.make 1285 0) i)).
    { intro i. rewrite PArray.get_make. rewrite (proj1 (proj1 E)).
      exact (proj1 (proj1 (proj1 (SignalOrder.ordered _ PlanRows.ordered (sensor q p))))). }
    intro i. exact (project _ _ _ _ G A (Lit.lit i)).
  Qed.
  Definition after q ps:=fold_left (Sequential.tick circuit) ps q.
  Definition last b q vs:=fold_left capture (SwitchMacro.signals b vs) q.
  Lemma all q ps ss:logical q ps ss ->
    forall u,agrees q u -> agrees (after q ps) (fold_left capture ss u).
  Proof.
    revert q ss. induction ps as [|p ps IH];intros q [|s ss] H u A.
    - exact A.
    - pose proof (length_ok _ _ (proj1 H)) as L;discriminate L.
    - pose proof (length_ok _ _ (proj1 H)) as L;discriminate L.
    - destruct (proj1 (step _ _ _ _ _) H) as [E T].
      exact (IH _ _ T (capture u s) (at_edge _ _ _ E)).
  Qed.
  Theorem recover b q ps vs hs:RouteScene.read b ->
    SwitchMacro.trace b q ps vs hs -> agrees (after q ps) (last b q vs).
  Proof.
    intros B H. pose proof (proj1 (proj1 (SwitchMacro.refine _ B _ _ _ _) H)) as T.
    exact (all q ps _ (proj1 (WaveCircuit.simulation _ _ _) T) q (fun _=>eq_refl)).
  Qed.
End CutState.
