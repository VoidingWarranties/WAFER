(* SPDX-License-Identifier: Apache-2.0 *)
(* End to end, from raw input and a cold pair of circuits through
   staging, optional start and guest calls on those same circuits. *)
From Sable Require Export TreeGuest TreeHandoff TreeEffects.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module TreeSystem.
  Import TreeBench HostModule.
  Local Open Scope N_scope.
  Local Opaque TreeGuardRun.latch TreeGuardRun.output TreeInit.start TreeBoard.observed
    TreeHandoff.wire TreeGuardPhase.clean TreeHandoff.ended.
  Definition ordinary (rs:list EchoCheck.observation):=
    forallb (fun r=>EchoCheck.status r<=?7) rs.
  Lemma codes ts:ordinary (map EchoCheck.output ts)=EchoHistory.outcomes ts.
  Proof.
    unfold ordinary,EchoHistory.outcomes. induction ts as [|t ts IH];[reflexivity|].
    cbn [map forallb]. rewrite IH. reflexivity.
  Qed.
  Section EndToEnd.
    Context (gc:TreeArena.policy) (cap:N) (xs:list N) (n:N) (ys:list N).
    Hypothesis input:TreeInit.input xs n ys.
    Local Notation grants:=(TreeHandoff.grants gc cap xs n ys).
    Local Notation wire:=(TreeHandoff.wire gc cap xs n ys).
    Local Notation observe:=(TreeBoard.observed xs n ys).
    Local Notation fits:=(TreeTerminal.fits gc cap xs n ys).
    Local Notation decision:=(TreeStage.decision xs n ys).
    Local Notation evidence:=(TreeStage.grant_evidence xs n ys).
    Local Notation R:=(proj1 (TreeInit.certified _ _ _ input)).
    Definition generation s es g rs last:=
      TreeHandoff.bounded es /\ exists v,grants s es g v /\ TreeGuest.stream g None v rs last.
    Definition effects g rs ts last:=
      map EchoCheck.output ts=rs /\ TreeEchoSchedule.counted g ts /\
      published last (Session.released (file g) ts).
    Definition specification g rs last:=
      evidence g /\ exists ts,effects g rs ts last /\
        EchoHistory.meaning g None [] (final g) ts /\
        exists y u,GuestEffects.history g None [] (final g) ts y u.
    Theorem refine s es g rs last:generation s es g rs last -> specification g rs last.
    Proof.
      intros [B [v [G T]]]. destruct (TreeHandoff.granted _ _ _ _ _ R _ _ _ _ B G) as [E Q].
      destruct (TreeGuest.decode _ _ _ _ _ (proj1 E) T None I) as [ts [C H]].
      destruct (TreeEchoSchedule.checked _ _ _ _ (proj1 E) Q C) as [M [K L]].
      split;[exact E|]. exists ts. split.
      - split;[exact H|]. split;[exact K|].
        intros i W. exact (TreeGuardSession.published _ _ _ L W).
      - split;[exact M|]. exact (TreeEffects.chain _ _ _ _ _ _ (proj1 E) C Q I _ _
          (EchoHistory.initial _ (proj1 E))).
    Qed.
    Theorem statuses s es g rs last:generation s es g rs last -> Forall TreeEffects.allowed rs.
    Proof.
      intro W. destruct (refine _ _ _ _ _ W) as [_ [ts [[<- _] [_ [y [u H]]]]]].
      exact (TreeEffects.replies _ _ _ _ _ _ _ H).
    Qed.
    Definition permitted g rs last:=
      evidence g /\ exists ts y u,effects g rs ts last /\
        EchoHistory.steps g [] (final g) ts y u.
    Theorem reduces s es g rs last:generation s es g rs last -> ordinary rs=true ->
      permitted g rs last.
    Proof.
      intros W H. destruct (refine _ _ _ _ _ W) as [E [ts [[<- C] [M _]]]].
      rewrite codes in H. destruct (EchoHistory.calls _ _ _ _ _ M H) as [y [u J]].
      split;[exact E|]. exists ts,y,u. exact (conj (conj eq_refl C) J).
    Qed.
    Definition implements s es d g ts last:=exists v,
      grants s es g v /\ TreeEchoWire.live g d O None v ts last.
    Theorem encode:fits -> exists k,forall s es,served k es ->
      forall g ts d,decision (TreeStage.Admit g) -> TreeEchoWire.sequence g true None ts ->
      TreeBenchCalls.fair d -> exists last,generation s es g (map EchoCheck.output ts) last /\
        implements s es d g ts last.
    Proof.
      intro F. destruct (TreeHandoff.timely gc cap xs n ys R) as [k A].
      exists k. intros s es P g ts d H E D.
      destruct (proj2 (proj2 (proj2 (A s es P)) F g) H) as [v G].
      destruct (TreeHandoff.granted _ _ _ _ _ R _ _ _ _ (proj1 P) G) as [[K _] Q].
      destruct (TreeEchoWire.physical _ _ _ _ E d D O v Q) as [last [W _]].
      exists last. split.
      - split;[exact (proj1 P)|]. exists v. split;[exact G|].
        exact (TreeGuest.encode _ _ _ _ _ K D E O None _ _ eq_refl I W).
      - exists v. split;[exact G|]. exact (TreeEchoWire.implement _ _ _ _ _ _ _ K W None I).
    Qed.
    Definition verdict s es d:=exists ps u m c,
      wire s es ps u m (Some c) /\ observe m c=d.
    Definition accounted s es:=started s /\
      (exists ps u m code,wire s es ps u m code) /\
      (forall ps u m,wire s es ps u m None ->
         exists r,TreeGuardPhase.linked u Handoff.Boot r) /\
      (forall ps u m c,wire s es ps u m (Some c) ->
         TreeGuardLink.committed Handoff.Boot u c /\
         TreeTerminal.report gc cap xs n ys m c /\
         TreeHandoff.result gc cap xs n ys (TreeHandoff.ended s ps u) m c).
    Theorem complete:exists k,forall s es,TreeHandoff.bounded es ->
      accounted s es /\
      (served k es ->
        (exists v,verdict s es v) /\
        (forall ps u m code,wire s es ps u m code -> code<>None) /\
        (fits -> forall v,verdict s es v <-> decision v)).
    Proof.
      destruct (TreeTerminal.all gc cap xs n ys R) as [k H].
      exists k. intros s es B.
      destruct (H _ (chip (stage s)) es (TreeHandoff.start s) B) as [Z [M P]].
      split.
      - split;[exact (boot s)|]. split;[exact Z|]. split;[exact M|].
        intros ps u m c W. exact (proj2 (TreeHandoff.finished _ _ _ _ _ R _ _ _ _ _ _ B W)).
      - intros [_ K]. destruct (P K) as [[ps [u [m [c D]]]] [A T]].
        split;[eexists _,_,_,_,_;exact (conj D eq_refl)|]. split;[|exact T].
        intros vs t b code C. destruct (A _ _ _ _ C) as [j [-> _]]. discriminate.
    Qed.
    Theorem locked s es ps u m c:TreeHandoff.bounded es -> wire s es ps u m (Some c) ->
      (forall g,observe m c<>TreeStage.Admit g) ->
      TreeHandoff.locked (TreeHandoff.ended s ps u).
    Proof. exact (TreeHandoff.closed _ _ _ _ _ R _ _ _ _ _ _). Qed.
  End EndToEnd.
End TreeSystem.
