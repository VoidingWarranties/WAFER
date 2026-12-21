(* SPDX-License-Identifier: Apache-2.0 *)
(* Each real device uses the computed switch network of its physical
   master. Tag zero denotes a metal alias. Time is a sequence of stable
   samples immediately before positive edges, including the reset edge. *)
From WAFER Require Export PlacedLibrary SignalTrace.
From Coq Require Import List Bool Lia Uint63.
Import ListNotations CellLogic.
Module WaveCircuit.
  Local Open Scope uint63_scope.
  Import SignalOrder PlanRows SignalTrace PowerModel.
  Local Opaque circuit plan PlacedLibrary.at_index SkyCells.lib.
  Definition alias d ss:=Forall (fun (s:levels)=>s (dest d)=s (hd 0 (args d))) ss.
  Definition active r (q:Valuation.t) ss:=
    if Format.tag r=?0 then alias (Format.item r) ss else
    match PlacedLibrary.at_index (Format.tag r) with
    | None=>False
    | Some (_,v)=>CellSamples.actual (LeafSummary.silicon v) (Format.item r) (stored q) ss end.
  Definition powered q ps ss:=drives ps ss /\ Forall (fun r=>active r q ss) plan.
  Lemma line d q ss:behavior d=Buffer ->
    (alias d ss <-> CellSamples.digital d q ss).
  Proof.
    intro E. unfold CellSamples.digital,satisfies. now rewrite E.
  Qed.
  Theorem selected r:In r plan -> (Format.tag r=?0)=false ->
    exists v,PlacedLibrary.at_index (Format.tag r)=Some (master_of r,v) /\
      LeafSummary.realizes (master_of r) v /\
      LibraryIndex.view_at (Format.tag r)=LeafSummary.abstract (master_of r) v /\
      exists data,
        LeafSummary.derive CellLibrary.file CellLibrary.masters DeviceInstance.defs
          (master_of r) data=Some v.
  Proof.
    intros I K. destruct (PlacedLibrary.available _ (proj1 (cell r I K))) as [v [E [V W]]].
    rewrite E in V. exists v. exact (conj E (conj (proj1 V) (conj W (proj2 V)))).
  Qed.
  Lemma match_row q ss r:Forall fixed ss -> In r plan ->
    (active r q ss <-> CellSamples.digital (Format.item r) (stored q) ss).
  Proof.
    intros F I. unfold active. destruct (Format.tag r=?0) eqn:K.
    - exact (line _ _ _ (proj1 (PlanRows.alias _ I K))).
    - destruct (selected r I K) as [v [E [R _]]]. rewrite E.
      destruct R as [_ [_ [_ [_ [_ [_ [_ M]]]]]]].
      exact (CellSamples.network _ _ _ _ _ (proj2 (cell r I K)) M F).
  Qed.
  Lemma rails ps ss:drives ps ss -> Forall fixed ss.
  Proof.
    intro D. induction D as [|p s ps ss [F _] D IH];constructor;assumption.
  Qed.
  Theorem simulation q ps ss:powered q ps ss <-> logical q ps ss.
  Proof.
    split;intros [B P];split;[exact B| |exact B|].
    - apply Forall_forall. intros r I.
      exact (proj1 (match_row q ss r (rails _ _ B) I) (proj1 (Forall_forall _ _) P _ I)).
    - apply Forall_forall. intros r I.
      exact (proj2 (match_row q ss r (rails _ _ B) I) (proj1 (Forall_forall _ _) P _ I)).
  Qed.
  Theorem realizable q ps:exists ss,powered q ps ss.
  Proof. destruct (total q ps) as [ss E]. exists ss. exact (proj2 (simulation _ _ _) E). Qed.
  Theorem sound q ps ss:powered q ps ss -> samples ss=Sequential.stream circuit q ps.
  Proof. intro R. exact (deterministic q ps ss (proj1 (simulation _ _ _) R)). Qed.
  Theorem reset q (p:Processor.inputs) ps:
    Bits.single (p RstN)=false ->
    (exists s ss,powered q (p::ps) (s::ss)) /\
    forall s ss,powered q (p::ps) (s::ss) ->
      samples ss=map Cut.sample
        (Processor.trace Processor.gate_step (lower_r Sequential.cleared) ps).
  Proof.
    intro Z. split.
    - destruct (realizable q (p::ps)) as [[|s ss] R].
      + pose proof (length_ok _ _ (proj1 R)) as L. discriminate L.
      + now exists s,ss.
    - intros s ss R. rewrite <-(proj2 (proj2 Routed.powered_macro) q p ps Z).
      exact (f_equal (@tl _) (sound _ _ _ R)).
  Qed.
End WaveCircuit.
