(* SPDX-License-Identifier: Apache-2.0 *)
(* One floor read from the GDS. The universal application, the recorded demo, finite run certificates and the two host outcomes all refer to that floor. *)
From WAFER Require Export HostedRefusal PanelExamples BoardScope ArenaPanel.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module WAFERRelease.
  Local Open Scope N_scope.
  Import TreeBench.
  Local Opaque TreeGuardRun.latch TreeGuardRun.output TreeGuardLink.connected
    GateDialogue.history PowerModel.circuit TreeDock.wire TreeFinish.observed
    TreeDelivery.cycles TreeProfile.space TreeHandoff.wire TreeBoard.observed
    TreeDuration.measured TreeDelivery.pins TreePilot.verdict TreeInit.start
    Compact.predict CatalogBytes.decode HostModule.install Closed.run.
  Local Notation sample:=EchoEdges.hosted.
  Local Notation xs:=(RapidBoot.bytes sample).
  Local Notation n:=(RapidBoot.count sample).
  Local Notation ys:=(RapidBoot.catalog sample).
  Local Notation budget:=(TreeDelivery.cycles 13998298).
  Local Notation entry:=HostedRefusal.entry.
  Lemma matched g us y:EchoProof.input sample g us ->
    TreeStage.decision xs n ys (TreeStage.Admit y) -> y=g.
  Proof.
    intros [_ [_ [D [P Q]]]]. unfold TreeStage.decision. rewrite D.
    intros [b [is [es [vs [C [_ E]]]]]]. apply TreeStage.prediction in C.
    unfold HostLink.checked in P. rewrite P in C. injection C as <- <- <- <-.
    rewrite Q in E. now injection E.
  Qed.
  Section Geometry.
    Context (b:RouteScene.floor) (R:Contact.piece->Contact.piece->Prop).
    Definition abort:=exists g us z,EchoProof.input sample g us /\ HostedRefusal.response g z /\
      forall s,exists v l,PanelBoot.grant b R xs n ys s (TreeBench.steady budget) g v l /\
        forall d,TreeBenchCalls.fair d ->
        exists last k,Panel.physical b R s (Panel.plus l k) last /\
          HostedPanel.result (HostedDemo.view g) HostedRefusal.reject HostedRefusal.disabled []
            [(entry,z)] last /\ published last false.
    Record contract:Prop:=Checked {
      universal:HostedSystem.implements b R;
      pins:BoardReplay.covers b R BoardImage.samples;
      measured:forall ts ss,Forall ArenaTrial.checked ts -> Forall2 ArenaGuest.record ts ss ->
        Forall2 (ArenaPanel.session b R) ts ss;
      addition:PanelExamples.example b R SampleImage.bytes 0 [] 2030540 TreeExamples.plus;
      aliased:PanelExamples.run b R EchoEdges.aliases 6910348 EchoEdges.writes;
      callbacks:PanelExamples.run b R sample 13998298 EchoEdges.traffic;
      refused:abort;
      hidden:PanelExamples.run b R TagCases.trap 3237194 TagCases.effects;
      extensions:PanelExamples.failure b R BootCases.extension 0 [] 1338809
         (TreeStage.Reject Install.BadBytes)
    }.
    Hypothesis B:RouteScene.read b.
    Hypothesis H:Connectivity.interpretation R.
    Theorem denied:abort.
    Proof.
      destruct HostedRefusal.trapping_start as [g [us [z [P [Y T]]]]].
      destruct TreeExamples.callbacks as [[I _] [y [V O0]]].
      pose proof (matched g us y P (proj1 (TreePilot.exact _ _ _ _) V)) as F. subst y.
      exists g,us,z. split;[exact P|]. split;[exact Y|]. intro s.
      destruct (O0 s _ TreeBenchCalls.prompt (TreeBench.available budget) TreeBenchCalls.immediate)
        as [_ [last [G _]]].
      destruct (proj2 (WAFERProof.same _ _ _ I _ _ _ _ _) G) as [L [v [A _]]].
      destruct (proj2 (PanelBoot.exposed _ _ _ _ _ B H I _ _ _ _ L) A) as [l J].
      pose proof (proj2 (PanelBoot.accepted _ _ _ _ _ B H I _ _ _ _ _ L J)) as Q.
      exists v,l. split;[exact J|].
      exact (T b R B H s l v (PanelBoot.delivery _ _ _ _ _ B H _ _ _ _ _ J) Q).
    Qed.
    Theorem complete:contract.
    Proof.
      constructor.
      - exact (HostedSystem.system b R B H).
      - exact (BoardReplay.metal b R _ B H BoardImage.outputs).
      - exact (ArenaPanel.all b R B H).
      - exact (PanelExamples.addition b R B H).
      - exact (PanelExamples.aliases b R B H).
      - exact (PanelExamples.callbacks b R B H).
      - exact denied.
      - exact (proj1 (PanelExamples.hidden b R B H)).
      - exact (PanelExamples.extension b R B H).
    Qed.
  End Geometry.
  Theorem wafer:TreeGuardEnd.physical /\ EndToEnd.firmware /\
    exists b,MetalProof.package b /\
      contract b (fun p q=>Contact.possible p q=true) /\
      forall R,Connectivity.interpretation R -> contract b R.
  Proof.
    destruct HostedSystem.wafer as [G [F [b [M _]]]].
    split;[exact G|]. split;[exact F|]. exists b. split;[exact M|].
    split;[exact (complete b _ (proj1 M) Connectivity.possible_interpretation)|].
    intros R H. exact (complete b R (proj1 M) H).
  Qed.
End WAFERRelease.
