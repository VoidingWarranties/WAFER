(* SPDX-License-Identifier: Apache-2.0 *)
(* Index digital levels by the actual component labels used in the
   layout, so every metal alias has one and the same signal. *)
From WAFER Require Export RouteSeal WaveCircuit.
From Coq Require Import List Bool ZArith Lia Uint63.
Import ListNotations CellLogic.
Module WireLevels.
  Import SignalOrder PlanRows SignalTrace RouteSeal Format.
  Local Open Scope uint63_scope.
  Local Opaque plan.
  Definition read t (v:levels):levels:=fun i=>v (NetNames.wire t i).
  Definition label (s:levels):levels:=fun j=>s (j-1).
  Definition agrees (s u:levels):=forall i,s i=u i.
  Lemma inverse i:1+i-1=i.
  Proof.
    apply Uint63.to_Z_inj. rewrite Uint63.sub_spec,Uint63.add_spec,Zminus_mod_idemp_l.
    replace (to_Z 1+to_Z i-to_Z 1)%Z with (to_Z i) by lia.
    exact (Z.mod_small _ _ (Uint63.to_Z_bounded i)).
  Qed.
  Lemma live t i:directory t -> (i <? 120000)=true -> NetNames.wire t i<>0.
  Proof.
    intros D L. assert (H:(normal (NetNames.alias t) i <? 120000)=true).
    { destruct (i <? first) eqn:E;[exact (proj1 (resolution t i D E))|].
      unfold normal. rewrite E. exact L. }
    generalize H. change ((normal (NetNames.alias t) i <? 120000)=true ->
      1+normal (NetNames.alias t) i<>0).
    generalize (normal (NetNames.alias t) i) as x. intros x B Z.
    apply Uint63.ltb_spec in B. change (to_Z x<120000)%Z in B.
    apply (f_equal to_Z) in Z. rewrite Uint63.add_spec,Uint63.to_Z_0,Uint63.to_Z_1 in Z.
    pose proof (Uint63.to_Z_bounded x) as X.
    assert (R:(120001<Uint63.wB)%Z) by reflexivity.
    rewrite Z.mod_small in Z by lia. lia.
  Qed.
  Definition same_net (s:levels):=
    forall r,In r plan -> (tag r=?0)=true -> s (target r)=s (source r).
  Lemma across t s:directory t -> same_net s -> agrees s (read t (label s)).
  Proof.
    intros D E i. unfold read,label. change (s i=s (1+normal (NetNames.alias t) i-1)).
    rewrite inverse. destruct (i <? first) eqn:L.
    - destruct (proj2 (resolution _ _ D L)) as [A|[r [I [K [T S]]]]].
      + exact (f_equal s A).
      + exact (eq_trans (f_equal s (eq_sym T)) (eq_trans (E r I K) (f_equal s S))).
    - unfold normal. now rewrite L.
  Qed.
  Lemma coincident q ps ss s:WaveCircuit.powered q ps ss -> In s ss -> same_net s.
  Proof.
    intros [_ H] I r J K. pose proof (proj1 (Forall_forall _ _) H _ J) as A.
    cbv beta in A. unfold WaveCircuit.active in A. rewrite K in A.
    exact (proj1 (Forall_forall _ _) A _ I).
  Qed.
  Lemma equation f s u d:agrees s u -> satisfies f s d -> satisfies f u d.
  Proof.
    intros A E. unfold satisfies in *. destruct (behavior d).
    - exact E.
    - now rewrite <-!A.
    - now rewrite <-A.
    - rewrite <-A. rewrite <-(map_ext _ _ A (args d)). exact E.
  Qed.
  Lemma balance p f s u:agrees s u -> equilibrium p f s -> equilibrium p f u.
  Proof.
    intros A [[G C] H]. split.
    - unfold fixed. rewrite <-!A. exact (conj G C).
    - apply Forall_forall. intros d D.
      exact (equation _ _ _ _ A (proj1 (Forall_forall _ _) H _ D)).
  Qed.
  Lemma extensional q ps ss us:Forall2 agrees ss us ->
    logical q ps ss -> logical q ps us.
  Proof.
    intro K. revert q ps. induction K as [|s u ss us A _ IH];intros q ps H;[exact H|].
    destruct ps as [|p ps].
    - pose proof (length_ok _ _ (proj1 H)) as L. discriminate L.
    - destruct (proj1 (step _ _ _ _ _) H) as [E R].
      exact (proj2 (step _ _ _ _ _) (conj (balance _ _ _ _ A E) (IH _ _ R))).
  Qed.
  Definition settles t q ps vs:=WaveCircuit.powered q ps (map (read t) vs).
  Theorem projects t q ps ss:directory t -> WaveCircuit.powered q ps ss ->
    settles t q ps (map label ss).
  Proof.
    intros D E. unfold settles. apply WaveCircuit.simulation.
    refine (extensional _ _ _ _ _ (proj1 (WaveCircuit.simulation _ _ _) E)).
    rewrite map_map. assert (K:Forall same_net ss).
    { apply Forall_forall. exact (fun s I=>coincident _ _ _ _ E I). }
    clear E. induction K as [|s ss H _ IH];constructor;[exact (across t s D H)|exact IH].
  Qed.
  Theorem realization t q ps:directory t -> exists vs,settles t q ps vs.
  Proof.
    intro D. destruct (WaveCircuit.realizable q ps) as [ss S].
    exists (map label ss). exact (projects _ _ _ _ D S).
  Qed.
End WireLevels.
