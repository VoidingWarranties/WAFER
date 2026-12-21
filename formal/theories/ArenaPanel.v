(* SPDX-License-Identifier: Apache-2.0 *)
(* Concrete observations for one or more independent inputs. Time
   is certified first. The physical trace continues across the same
   grant into the start function and every later request. *)
From WAFER Require Export ArenaGuest.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display TreeBench.
Module ArenaPanel.
  Import ArenaStamp ArenaTrial.
  Local Open Scope N_scope.
  Local Opaque PowerModel.circuit TreeGuardRun.output TreeGuardRun.latch
    TreeDock.wire TreeFinish.observed GateDialogue.history TreeDelivery.cycles
    TreeProfile.space ArenaTrial.outcome Panel.physical PanelBoot.grant.
  Local Notation cycles:=TreeDelivery.cycles.
  Local Notation accept:=TreeStage.Admit.
  Section Board.
    Context (b:RouteScene.floor) (R:Contact.piece->Contact.piece->Prop).
    Local Notation grant:=(PanelBoot.grant b R).
    Local Notation schedule:=(PanelSystem.scheduled b R).
    Local Notation terminal:=(PanelStartup.terminal b R).
    Local Notation seen:=(Panel.physical b R).
    Definition guest xs n ys s es d g rs:=
      exists last l,schedule xs n ys s es d g rs last l /\
      seen s l last /\ published last (TreePilot.release rs) /\
      Forall TreeEffects.allowed rs /\
      TreeSystem.specification xs n ys g rs last /\
      (TreeSystem.ordinary rs=true -> TreeSystem.permitted xs n ys g rs last).
    Definition rejected xs n ys s es v:=
      (exists ps u a l,PanelBoot.deny b R xs n ys s es ps u a 0 l /\
        seen s l (refused (TreeHandoff.ended s ps u)) /\
        TreeFinish.observed xs n ys a 0=v /\
        published (refused (TreeHandoff.ended s ps u)) false) /\
      (forall g y l,~grant xs n ys s es g y l).
    Definition session t rs:=good b R t /\
      forall s es,served (cycles (moves t)) es ->
      let xs:=code t in let n:=imports t in let ys:=entries t in
      match outcome t with
      | accept g=>forall d,TreeBenchCalls.fair d -> guest xs n ys s es d g rs
      | v=>rs=[] /\ rejected xs n ys s es v end.
    Hypothesis B:RouteScene.read b.
    Hypothesis H:Connectivity.interpretation R.
    Lemma accept_run xs n ys s es g rs:
      TreeProfile.input xs n ys -> TreeHandoff.bounded es -> terminal xs n ys s es (accept g) ->
      (exists ts,TreeEchoWire.sequence g true None ts /\ map EchoCheck.output ts=rs) ->
      forall d,TreeBenchCalls.fair d -> guest xs n ys s es d g rs.
    Proof.
      intros I L [v [h J]] [ts [E Z]] d F.
      destruct (PanelBoot.accepted _ _ _ _ _ B H I _ _ _ _ _ L J) as [[K _] Q].
      destruct (TreeEchoWire.physical _ _ _ _ E _ F O v Q) as [y [W U]].
      destruct (PanelSchedule.replay _ _ B H _ _ _ _ _ K F E O None _ _ eq_refl Logic.I W)
        as [out [l [N Y]]].
      assert (X:schedule xs n ys s es d g rs y (Panel.plus h l)).
      { split;[exact L|]. exists v,h,out,l,ts. rewrite <-Z.
        exact (conj J (conj Y (conj eq_refl (conj eq_refl N)))). }
      pose proof (PanelSystem.project _ _ _ _ _ _ _ _ _ _ _ _ X) as G.
      destruct (PanelSystem.sound _ _ _ _ _ B H I _ _ _ _ _ _ G) as [D [_ T]].
      exists y,(Panel.plus h l). split;[exact X|]. split;[exact D|]. split;[|exact T].
      rewrite <-Z,<-(TreePilot.flag _ _ _ _ U).
      destruct (TreeEchoSchedule.checked _ _ _ _ K Q U) as [_ [_ S0]].
      intros p A. exact (TreeGuardSession.published _ _ _ S0 A).
    Qed.
    Lemma reject_run xs n ys s es v:
      TreeProfile.input xs n ys -> TreeHandoff.bounded es ->
      (forall ps u a c l,PanelBoot.boot b R xs n ys s es ps u a c l -> c=Some 0) ->
      (forall r,terminal xs n ys s es r <-> v=r) ->
      (forall g,v<>accept g) -> rejected xs n ys s es v.
    Proof.
      intros I L N T D. split.
      - destruct (proj1 (PanelStartup.same _ _ _ _ _ B H I _ _ _ L) (proj2 (T v) eq_refl))
          as [ps [u [a [c [W E]]]]].
        destruct (proj2 (PanelBoot.exact _ _ _ _ _ B H _ _ _ _ _ _) W) as [l P].
        pose proof (N _ _ _ _ _ P) as M. injection M as ->.
        assert (A:forall g,TreeFinish.observed xs n ys a 0<>accept g) by (rewrite E;exact D).
        destruct (proj2 (PanelBoot.rejected _ _ _ _ _ B H I _ _ _ _ _ _ L)
          (conj W A)) as [log J].
        destruct (TreeResult.result _ _ _ I _ _ _ _ _ _ L W) as [_ [_ C]].
        assert (K:TreeHandoff.locked (TreeHandoff.ended s ps u)).
        { unfold TreeResult.closing in C. rewrite E in C.
          destruct v;try exact C. exfalso. exact (D _ eq_refl). }
        exists ps,u,a,log. exact (conj J (conj (PanelBoot.refusal _ _ _ _ _ B H _ _ _ _ _ _ _ J)
          (conj E (proj2 (proj2 K))))).
      - intros g y l G. apply (D g). apply (proj1 (T (accept g))). now exists y,l.
    Qed.
    Theorem single t rs:checked t -> ArenaGuest.record t rs -> session t rs.
    Proof.
      intros [K V] G.
      pose proof (ArenaTrial.replay _ _ _ _ _ B H (proj1 V) _ (ArenaTrial.within _ K)) as P.
      split;[exact (conj V P)|].
      intros s es L. destruct (proj1 (proj2 P) s es L) as [_ [N T]].
      change (forall r,terminal (code t) (imports t) (entries t) s es r <-> outcome t=r) in T.
      specialize (G V). cbn zeta. destruct (outcome t) as [g|r| | | ].
      1:exact (accept_run _ _ _ _ _ _ _ (proj1 V) (proj1 L) (proj2 (T _) eq_refl) G).
      all:split;[exact G|eapply reject_run;[exact (proj1 V)|exact (proj1 L)|exact N|exact T|intros;discriminate]].
    Qed.
    Theorem all ts ss:Forall checked ts -> Forall2 ArenaGuest.record ts ss -> Forall2 session ts ss.
    Proof.
      intros E P. revert E. induction P as [|t r ts ss T U IH];intro E;constructor.
      - exact (single _ _ (Forall_inv E) T).
      - exact (IH (Forall_inv_tail E)).
    Qed.
  End Board.
  Definition released ts ss:=TreeGuardEnd.physical /\ EndToEnd.firmware /\
    exists b,MetalProof.package b /\
      Forall2 (session b (fun p q=>Contact.possible p q=true)) ts ss /\
      forall R,Connectivity.interpretation R -> ReleaseProof.implements b R /\
        Forall2 (session b R) ts ss.
  Theorem route ts ss:Forall checked ts -> Forall2 ArenaGuest.record ts ss -> released ts ss.
  Proof.
    intros C D. destruct ReleaseProof.wafer as [X [F [b [M [_ A]]]]].
    split;[exact X|]. split;[exact F|]. exists b. split;[exact M|].
    split;[exact (all _ _ (proj1 M) Connectivity.possible_interpretation ts ss C D)|].
    intros R H. exact (conj (A _ H) (all _ _ (proj1 M) H ts ss C D)).
  Qed.
End ArenaPanel.
