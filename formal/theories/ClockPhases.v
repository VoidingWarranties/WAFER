(* SPDX-License-Identifier: Apache-2.0 *)
(* One settled low phase per sample and a following high clock phase.
   Only clock distribution and power are constrained in the high phase.
   Each storage cell admits arbitrary data changes after its capture. *)
From Sable Require Export WireLevels ClockTree PinMap.
From Coq Require Import List Bool ZArith Uint63.
Import ListNotations CellLogic.
Module ClockPhases.
  Import PlanRows RouteSeal SignalOrder ClockTree WireLevels.
  Local Open Scope uint63_scope.
  Local Opaque plan ClockIndex.tree.
  Definition raised (v:levels):levels:=
    fun j=>if PArray.get ClockIndex.tree (j-1) then true else v j.
  Definition driven t (v:levels) b:=
    read t v 1=true /\ read t v 2=b /\ phase (read t v).
  Lemma index t i:directory t -> marked i -> NetNames.wire t i=1+i.
  Proof.
    intros D H. destruct (i <? Format.first) eqn:L.
    - unfold marked in H. rewrite (external _ L) in H. apply Uint63.eqb_spec in H.
      subst i. exact (PinMap.primary t 2 D eq_refl).
    - unfold NetNames.wire. now rewrite L.
  Qed.
  Lemma high t v i:directory t -> marked i -> read t (raised v) i=true.
  Proof.
    intros D H. unfold read,raised. rewrite (index _ _ D H),inverse.
    unfold marked in H. rewrite H. reflexivity.
  Qed.
  Lemma rail t v i:directory t -> (i <? 21)=true -> (i=?2)=false ->
    read t (raised v) i=read t v i.
  Proof.
    intros D L K. unfold read,raised. rewrite (PinMap.primary _ _ D L),inverse.
    assert (P:(i <? Format.first)=true).
    { apply Uint63.ltb_spec in L. apply Uint63.ltb_spec.
      exact (Z.lt_trans _ (to_Z 21) (to_Z Format.first) L eq_refl). }
    rewrite (external _ P),K. reflexivity.
  Qed.
  Lemma pulse t v:directory t -> driven t v false -> driven t (raised v) true.
  Proof.
    intros D [S [_ [G _]]]. assert (Y:read t (raised v) 0=false).
    { rewrite (rail t v 0 D eq_refl eq_refl). exact G. }
    split;[rewrite (rail t v 1 D eq_refl eq_refl);exact S|].
    split;[exact (high _ _ _ D two)|]. split;[exact Y|].
    intros r I B O. apply (proj2 (follows _ _ Y I B)).
    assert (A:marked (source r)).
    { unfold marked. rewrite (passed _ I B). exact O. }
    exact (eq_trans (high t v _ D O) (eq_sym (high t v _ D A))).
  Qed.
  Lemma power ps ss:SignalTrace.drives ps ss -> Forall (fun s:levels=>s 1=true) ss.
  Proof.
    intro D. induction D as [|p s ps ss [_ H] _ IH];constructor;[|exact IH].
    exact (proj1 (Forall_forall _ _) H (Powered.fixed 1 0) (or_introl eq_refl)).
  Qed.
  Local Opaque PowerModel.circuit.
  Lemma source_phase t q ps vs v:
    settles t q ps vs -> In v vs -> driven t v false.
  Proof.
    intros S I. pose proof (in_map (read t) _ _ I) as J.
    destruct (ClockTree.low _ _ _ _ S J) as [P L].
    split;[|exact (conj L P)].
    exact (proj1 (Forall_forall _ _) (power _ _ (proj1 S)) _ J).
  Qed.
  Definition cycle t v h:=driven t v false /\ driven t h true.
  Definition active t q ps vs hs:=settles t q ps vs /\ Forall2 (cycle t) vs hs.
  Lemma build t q ps vs:directory t -> settles t q ps vs ->
    active t q ps vs (map raised vs).
  Proof.
    intros D S. split;[exact S|].
    assert (H:Forall (fun v=>cycle t v (raised v)) vs).
    { apply Forall_forall. intros v I. pose proof (source_phase _ _ _ _ v S I) as P.
      exact (conj P (pulse _ _ D P)). }
    clear S. induction H;constructor;assumption.
  Qed.
  Theorem both t q ps:directory t -> exists vs hs,active t q ps vs hs.
  Proof.
    intro D. destruct (realization t q ps D) as [vs S].
    exists vs,(map raised vs). exact (build t q ps vs D S).
  Qed.
  Theorem sample t v h r:cycle t v h -> In r plan -> behavior (Format.item r)=Rising ->
    read t v (source r)=false /\ read t h (source r)=true /\
    ~chain plan (nth 1 (args (Format.item r)) 0).
  Proof.
    intros [[_ [L A]] [_ [H B]]] I E.
    destruct (clock _ A r I E) as [F K]. destruct (clock _ B r I E) as [G _].
    exact (conj (eq_trans F L) (conj (eq_trans G H) K)).
  Qed.
End ClockPhases.
