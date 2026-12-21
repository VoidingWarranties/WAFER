(* SPDX-License-Identifier: Apache-2.0 *)
(* Concrete witnesses do not assume a guest image. From all initial
   circuit states and with sufficient service they establish a complete
   round trip at a measured boot budget and an exact guest trace. *)
From WAFER Require Export TreeDuration.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module TreePilot.
  Import TreeBench HostModule.
  Local Open Scope N_scope.
  Local Opaque PowerModel.circuit TreeGuardRun.output TreeGuardRun.latch
    TreeHandoff.wire TreeBoard.observed Closed.run EchoCheck.execution
    TreeGuardPhase.clean TreeDuration.measured TreeDelivery.cycles.
  Local Notation gc:=TreeProfile.collect.
  Local Notation cap:=TreeProfile.cap.
  Definition release (rs:list EchoCheck.observation):=match rs with
    | []=>true
    | o::_=>match EchoCheck.input o with Some _=>true|None=>EchoCheck.status o=?0 end end.
  Lemma flag g q ts last:TreeEchoSchedule.series g true None q ts last ->
    Session.released (file g) ts=release (map EchoCheck.output ts).
  Proof.
    intro S0. inversion S0 as [first prev y F|first prev y a l f t u z tail last0 A K D M C];subst.
    - unfold Session.released. now rewrite (F eq_refl).
    - destruct A as [_ E]. unfold Session.released,release.
      cbn [EchoCheck.output EchoCheck.input EchoCheck.status map fst snd].
      unfold EchoChoice.key. destruct (Session.key a) eqn:X;cbn [Exports.first] in E;
        destruct E as [H _];change (mod_start (Binary.ast (file g))) with (Binary.start (file g)) in H;
        rewrite H;reflexivity.
  Qed.
  Lemma transfer g first original ts:EchoWire.sequence g first original ts ->
    TreeEchoWire.sequence g first original ts.
  Proof. induction 1;[now constructor|econstructor;eassumption]. Qed.
  Section Program.
    Context (xs:list N) (n:N) (ys:list N).
    Local Notation raw:=(Request.prepare (xs,n,ys)).
    Local Notation evidence:=(TreeStage.decision xs n ys).
    Local Notation measured:=(TreeDuration.measured xs n ys).
    Local Notation generation:=(TreeSystem.generation gc cap xs n ys).
    Local Notation grants:=(TreeHandoff.grants gc cap xs n ys).
    Definition verdict:=TreeStage.decide xs n ys raw.
    Theorem exact v:verdict=v <-> evidence v.
    Proof.
      destruct (TreeDelivery.complete xs n ys) as [_ [_ [_ [_ [k [z [_ [_ [_ [Y _]]]]]]]]]].
      unfold verdict. rewrite <-(TreeStage.delivered _ _ _ _ _ Y).
      exact (TreeStage.classified _ _ _ _ _ Y).
    Qed.
    Definition verify rs:=match verdict with
      | TreeStage.Admit g=>EchoCheck.execution g true None rs|_=>false end.
    Definition certified k:=TreeProfile.input xs n ys /\ measured k=true.
    Definition demo k rs:=certified k /\ exists g,verdict=TreeStage.Admit g /\
      forall s es d,served (TreeDelivery.cycles k) es -> TreeBenchCalls.fair d ->
        TreeDuration.cycle xs n ys k s es /\
        exists last,generation s es g rs last /\
          TreeSystem.permitted xs n ys g rs last /\ published last (release rs) /\
          exists v ts,grants s es g v /\ TreeEchoWire.live g d O None v ts last /\
            map EchoCheck.output ts=rs.
    Theorem execution k rs:certified k -> verify rs=true -> demo k rs.
    Proof.
      intros B J. split;[exact B|]. unfold verify in J.
      destruct verdict as [g| | | | ] eqn:G;try discriminate.
      exists g. split;[reflexivity|].
      destruct B as [X H]. apply exact in G.
      destruct (TreeStage.granted _ _ _ _ G) as [R _].
      destruct (EchoCheck.replay _ _ _ _ R J None I) as [ts [T [<- O0]]].
      pose proof (transfer _ _ _ _ T) as E.
      pose proof (TreeProfile.octets _ _ _ X) as P.
      intros s es d L F.
      pose proof (proj2 (proj2 (TreeDuration.physical _ _ _ X k H)) s es L) as A.
      split;[exact A|].
      destruct A as [_ [_ [_ [_ [U _]]]]].
      destruct (proj2 (U g) G) as [v V].
      destruct (TreeHandoff.granted gc cap _ _ _ (proj1 (TreeProfile.start _ _ _ X))
        _ _ _ _ (proj1 L) V) as [_ Q].
      destruct (TreeEchoWire.physical _ _ _ _ E d F O v Q) as [last [W Y]].
      exists last.
      assert (Z:generation s es g (map EchoCheck.output ts) last).
      { split;[exact (proj1 L)|]. exists v. split;[exact V|].
        exact (TreeGuest.encode _ _ _ _ _ R F E O None _ _ eq_refl I W). }
      split;[exact Z|]. split.
      - apply (TreeSystem.reduces _ _ _ _ _ P _ _ _ _ _ Z).
        now rewrite TreeSystem.codes.
      - split.
        + rewrite <-(flag _ _ _ _ Y).
          destruct (TreeEchoSchedule.checked _ _ _ _ R Q Y) as [_ [_ A]].
          intros i B. exact (TreeGuardSession.published _ _ _ A B).
        + exists v,ts. split;[exact V|]. split;[|reflexivity].
          exact (TreeEchoWire.implement _ _ _ _ _ _ _ R W None I).
    Qed.
    Definition refusal k v:=certified k /\ evidence v /\
      forall s es,served (TreeDelivery.cycles k) es ->
        (exists ps u m,TreeHandoff.wire gc cap xs n ys s es ps u m (Some 0)) /\
        (forall ps u m c,TreeHandoff.wire gc cap xs n ys s es ps u m c ->
          c=Some 0 /\ TreeBoard.observed xs n ys m 0=v /\
          TreeHandoff.locked (TreeHandoff.ended s ps u)) /\
        forall g rs last,~generation s es g rs last.
    Theorem rejected k v:certified k -> verdict=v ->
      (forall g,v<>TreeStage.Admit g) -> refusal k v.
    Proof.
      intros [X H] E D. split;[now split|]. split;[now apply exact|].
      intros s es P.
      destruct (proj2 (proj2 (TreeDuration.physical _ _ _ X k H)) s es P)
        as [_ [K [C [U [G _]]]]]. split;[exact K|]. split.
      - intros ps u m c W. pose proof (C _ _ _ _ W) as L. subst c.
        pose proof (proj2 (proj1 (proj2 (U _ _ _ W)) v) (proj1 (exact _) E)) as J.
        split;[reflexivity|]. split;[exact J|].
        apply (TreeHandoff.closed gc cap _ _ _ (proj1 (TreeProfile.start _ _ _ X))
          s es ps u m 0 (proj1 P) W). now rewrite J.
      - intros g rs last [_ [y [J T]]].
        apply (D g). rewrite <-E. apply exact. apply G. now exists y.
    Qed.
  End Program.
End TreePilot.
