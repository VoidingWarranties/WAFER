(* SPDX-License-Identifier: Apache-2.0 *)
(* Non-vacuity on the extracted floor. The examples fix bytes and
   observations and quantify over all initial chip and guard states.
   A concrete service schedule is included. *)
From WAFER Require Export ReleaseProof TreeExamples.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display TreeBench.
Module PanelExamples.
  Import TreePilot.
  Local Open Scope N_scope.
  Local Opaque TreeGuardRun.latch TreeGuardRun.output TreeGuardLink.connected
    GateDialogue.history PowerModel.circuit TreeDock.wire TreeFinish.observed
    TreeDelivery.cycles TreeProfile.space TreeHandoff.wire TreeBoard.observed
    TreeDuration.measured TreeDelivery.pins TreePilot.verdict TreeInit.start.
  Section Scene.
    Context (b:RouteScene.floor) (R:Contact.piece->Contact.piece->Prop).
    Local Notation scheduled:=(PanelSystem.scheduled b R).
    Local Notation physical:=(Panel.physical b R).
    Local Notation denied:=(PanelBoot.deny b R).
    Local Notation ready:=(TreeBenchCalls.prompt).
    Local Notation budget:=TreeDelivery.cycles.
    Local Notation end_at:=TreeHandoff.ended.
    Definition example xs n ys k rs:=
      forall s,exists g last log,
        scheduled xs n ys s (steady (budget k)) ready g rs last log /\
        physical s log last /\ TreeSystem.permitted xs n ys g rs last /\ published last (release rs).
    Definition failure xs n ys k r:=
      forall s,exists ps u a log,
        denied xs n ys s (steady (budget k)) ps u a 0 log /\
        physical s log (refused (end_at s ps u)) /\
        TreeFinish.observed xs n ys a 0=r /\ published (refused (end_at s ps u)) false.
    Hypothesis B:RouteScene.read b.
    Hypothesis H:Connectivity.interpretation R.
    Theorem accepted xs n ys k rs:demo xs n ys k rs -> TreeSystem.ordinary rs=true ->
      example xs n ys k rs.
    Proof.
      intros [[I M] [g [V T]]] O0 s. pose proof (available (budget k)) as D.
      pose proof TreeBenchCalls.immediate as F.
      destruct (T s _ ready D F) as [_ [last [G _]]].
      pose proof (proj1 (EndToEnd.sound _ _ _ I _ _ _ _ _ G)) as P.
      destruct P as [_ [ts [C Z]]].
      destruct (proj2 (WAFERProof.same _ _ _ I _ _ _ _ _) G) as [L [v [A _]]].
      destruct (proj2 (PanelBoot.exposed _ _ _ _ _ B H I _ _ _ _ L) A) as [h J].
      destruct (PanelBoot.accepted _ _ _ _ _ B H I _ _ _ _ _ L J) as [[K _] Q].
      pose proof (GuestReplay.realize _ _ K C) as E.
      destruct (TreeEchoWire.physical _ _ _ _ E _ F O v Q) as [y [W U]].
      destruct (PanelSchedule.replay _ _ B H _ _ _ _ _ K F E O None _ _ eq_refl Logic.I W)
        as [out [l [N Y]]].
      assert (X:scheduled xs n ys s (steady (budget k)) ready g rs y (Panel.plus h l)).
      { split;[exact L|]. exists v,h,out,l,ts. rewrite <-Z.
        exact (conj J (conj Y (conj eq_refl (conj eq_refl N)))). }
      pose proof (PanelSystem.project _ _ _ _ _ _ _ _ _ _ _ _ X) as G0.
      destruct (PanelSystem.sound _ _ _ _ _ B H I _ _ _ _ _ _ G0) as [D0 [_ [_ [_ A0]]]].
      exists g,y,(Panel.plus h l). split;[exact X|]. split;[exact D0|]. split;[exact (A0 O0)|].
      rewrite <-Z,<-(flag _ _ _ _ U). destruct (TreeEchoSchedule.checked _ _ _ _ K Q U) as [_ [_ S0]].
      intros p Y0. exact (TreeGuardSession.published _ _ _ S0 Y0).
    Qed.
    Theorem refused_boot xs n ys k r:refusal xs n ys k r ->
      (forall g,r<>TreeStage.Admit g) -> failure xs n ys k r.
    Proof.
      intros [[I M] [_ T]] N s. pose proof (available (budget k)) as D.
      destruct (T s _ D) as [[ps [u [m W]]] [Y _]].
      destruct (Y _ _ _ _ W) as [_ [E [_ [_ Z]]]].
      destruct (TreeDock.reverse xs n ys _ _ _ _ _ _ W) as [a [P G]].
      pose proof (eq_trans (TreeFinish.consistent xs n ys a m 0 G) E) as F.
      assert (A:forall g,TreeFinish.observed xs n ys a 0<>TreeStage.Admit g) by (rewrite F;exact N).
      destruct (proj2 (PanelBoot.rejected _ _ _ _ _ B H I _ _ _ _ _ _ (proj1 D))
        (conj P A)) as [l L]. exists ps,u,a,l.
      exact (conj L (conj (PanelBoot.refusal _ _ _ _ _ B H _ _ _ _ _ _ _ L) (conj F Z))).
    Qed.
    Definition run e k rs:=example (RapidBoot.bytes e) (RapidBoot.count e) (RapidBoot.catalog e) k rs.
    Theorem addition:example SampleImage.bytes 0 [] 2030540 TreeExamples.plus.
    Proof. exact (accepted _ _ _ _ _ TreeExamples.addition eq_refl). Qed.
    Theorem padded:example BootCases.padded 0 [] 635142 [].
    Proof. exact (accepted _ _ _ _ _ TreeExamples.padded eq_refl). Qed.
    Theorem aliases:run EchoEdges.aliases 6910348 EchoEdges.writes.
    Proof. exact (accepted _ _ _ _ _ TreeExamples.aliases eq_refl). Qed.
    Theorem callbacks:run EchoEdges.hosted 13998298 EchoEdges.traffic.
    Proof. exact (accepted _ _ _ _ _ TreeExamples.callbacks eq_refl). Qed.
    Theorem hidden:run TagCases.trap 3237194 TagCases.effects /\ release TagCases.effects=false.
    Proof. exact (conj (accepted _ _ _ _ _ (proj1 TreeExamples.hidden) eq_refl) (proj2 TreeExamples.hidden)). Qed.
    Ltac reject T:=eapply refused_boot;[exact T|intros;discriminate].
    Theorem truncated:failure BootCases.unfinished 0 [] 1107658 (TreeStage.Reject Install.BadBytes).
    Proof. reject TreeExamples.truncated. Qed.
    Theorem extension:failure BootCases.extension 0 [] 1338809 (TreeStage.Reject Install.BadBytes).
    Proof. reject TreeExamples.extension. Qed.
    Theorem invalid:failure BootCases.invalid 0 [] 799450 (TreeStage.Reject Install.Invalid).
    Proof. reject TreeExamples.invalid. Qed.
    Theorem missing:failure BootCases.external 0 [] 1049027 (TreeStage.Reject Install.Unlinked).
    Proof. reject TreeExamples.missing. Qed.
    Theorem segment:failure BootCases.segment 0 [] 1211879 (TreeStage.Reject Install.Segment).
    Proof. reject TreeExamples.segment. Qed.
    Theorem workspace:failure BootCases.over 0 [] 1305314 (TreeStage.Reject Install.Exhausted).
    Proof. reject TreeExamples.workspace. Qed.
    Theorem catalog:failure Binary.preamble 1 [] 2806 TreeStage.BadCatalog.
    Proof. reject TreeExamples.catalog. Qed.
  End Scene.
  Theorem transactions:exists b R,MetalProof.package b /\ Connectivity.interpretation R /\
      ReleaseProof.implements b R /\
      example b R SampleImage.bytes 0 [] 2030540 TreeExamples.plus /\
      run b R EchoEdges.aliases 6910348 EchoEdges.writes /\
      run b R EchoEdges.hosted 13998298 EchoEdges.traffic /\
      run b R TagCases.trap 3237194 TagCases.effects /\
      failure b R BootCases.extension 0 [] 1338809 (TreeStage.Reject Install.BadBytes).
  Proof.
    destruct ReleaseProof.wafer as [_ [_ [b [M [P _]]]]].
    pose proof (proj1 M) as B. pose proof Connectivity.possible_interpretation as H.
    exists b,(fun p q=>Contact.possible p q=true).
    exact (conj M (conj H (conj P (conj (addition _ _ B H) (conj (aliases _ _ B H)
      (conj (callbacks _ _ B H) (conj (proj1 (hidden _ _ B H)) (extension _ _ B H)))))))).
  Qed.
End PanelExamples.
