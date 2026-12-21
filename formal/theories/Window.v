(* SPDX-License-Identifier: Apache-2.0 *)
(* Finite service windows, even when the last edge is in the middle
   of a transaction. A timeout is a resource outcome of the supervisor. *)
From WAFER Require Export Bench.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Bench.
Module Window.
  Local Open Scope N_scope.
  Local Opaque PowerModel.circuit Sequential.tick Sequential.stream
    GuardRun.restore GuardRun.latch GuardRun.output GuardEvents.trace GateDialogue.history
    PhysicalState.observe PhysicalState.tick Peripheral.respond.
  Section Exact.
    Context {Y:Type} (dev:Peripheral.port Y).
    Lemma fuel j m l s z:Closed.run dev j m l s=Some z ->
      (Closed.clocks z<=j)%nat /\
      forall k,(Closed.clocks z<=k)%nat -> Closed.run dev k m l s=Some z.
    Proof.
      revert m l s z. induction j as [|j IH];intros m l s z;[discriminate|].
      cbn [Closed.run]. destruct (_ && _)%bool eqn:A;[discriminate|].
      destruct (Peripheral.respond _ _ _ _) as [[x|b c t u fs]|] eqn:E;[ | |discriminate].
      - intro W. injection W as <-. cbn [Closed.finish Closed.clocks].
        split;[lia|]. intros [|k] B;[lia|]. cbn [Closed.run]. now rewrite A,E.
      - destruct (Closed.run _ _ _ _ _) as [w|] eqn:K;[|discriminate].
        intro W. injection W as <-. destruct (IH _ _ _ _ K) as [G H].
        cbn [Closed.prefix Closed.clocks]. split;[lia|]. intros [|k] B;[lia|].
        cbn [Closed.run]. now rewrite A,E,H by lia.
    Qed.
    Theorem reproduce m l s z:Restriction.productive dev m l s ->
      Frontier.observed dev m l s z -> Closed.run dev (Closed.clocks z) m l s=Some z.
    Proof.
      intros H C. destruct (H (Closed.clocks z)) as [[j [w K]]|[a [es [out [r [v [B P]]]]]]].
      - rewrite (Frontier.decided _ _ _ _ _ C _ _ K). exact (proj2 (fuel _ _ _ _ _ K) _ (le_n _)).
      - pose proof (Frontier.cost _ _ _ _ _ _ _ _ _ _ P C). lia.
    Qed.
  End Exact.
  Definition unseal u (p:GuardPort.reply_pins):=
    let w:=sample u in GuardBus.supply true (GuardMode.Pins true false false false false false
      (fst (fst w)) (snd (fst w)) p).
  Definition abort u p:=State (reset u) (GuardRun.latch (board u) (unseal u p)).
  Definition stopped u:=forall p,
    GuardPhase.held (board u) (unseal u p) /\
    nth 14 (GuardRun.output (board u) (unseal u p)) false=false /\
    GuardPhase.clean (board (abort u p)) Handoff.Aborted /\
    published (abort u p) false.
  Theorem revoke u t r:GuardPhase.linked (board u) t r ->
    t<>Handoff.Idle -> stopped u.
  Proof.
    intros [S0 [F _]] N p. set (q:=board u) in *. set (v:=unseal u p).
    destruct (GuardMode.revoked _ (GuardRun.read v) _ F eq_refl eq_refl N)
      as [A [P [I [G D]]]].
    destruct (GuardRun.feedback q v S0) as [T K].
    assert (E:GuardPhase.clean (board (abort u p)) Handoff.Aborted).
    { split;[exact K|]. change (GuardMode.in_phase (GuardRun.restore (GuardRun.latch q v)) Handoff.Aborted /\
        GuardMode.packet (GuardRun.restore (GuardRun.latch q v))=GuardPort.zero).
      rewrite T. exact (conj A P). }
    split.
    - unfold GuardPhase.held. rewrite (proj1 (GuardPhase.endpoint _ _)),(proj2 (GuardPhase.endpoint _ _)).
      unfold GuardBus.pads. rewrite G. split;[reflexivity|exact I].
    - split.
      + rewrite GuardRun.visible,(proj1 (proj2 (GuardRun.status _ _))). exact D.
      + split;[exact E|]. intros w L. exact (GuardSession.published _ false _ E L).
  Qed.
  Lemma count {Y} (io:Peripheral.port Y) b r m es hs out:
    GuardTrace.wired io b r m es hs out -> (length hs<=length es)%nat.
  Proof. intro H. induction H;cbn [length];lia. Qed.
  Definition advance s ps q:=State (fold_left tick ps (reset s)) q.
  Definition slots es:=GuardTrace.turns (map GuardStore.noise es).
  Section Circuit.
    Context {Y:Type} (io:Peripheral.port Y) (m:Y) (t:Handoff.phase) (s:state)
      (es:list GuardStore.pulse).
    Local Notation q:=(board (pause s Wait)).
    Local Notation hist:=(GateBoot.pins (chip s) GuardBus.reset).
    Local Notation ds:=(map GuardStore.noise es).
    Local Notation dev:=(Protection.limited (Handoff.private t) io).
    Local Notation run:=(fun k=>Closed.run dev k m Peripheral.Idle PhysicalState.empty).
    Definition interval:=GuardFabric.circuit io m q PowerModel.circuit (chip s) GuardBus.reset es.
    Definition result ps:=GuardEvents.trace io q m es (hist ps).
    Definition signals ps u a c out:=
      GuardFabric.protocol io t m PowerModel.circuit (chip s) GuardBus.reset es ps out /\
      GuardLink.result t u a c out /\ GuardTrace.means io (Handoff.private t) m Peripheral.Idle (hist ps) out /\
      result ps=GuardEvents.final out.
    Lemma unique ps u a c rs v b y:interval ps u a c -> interval rs v b y ->
      ps=rs /\ u=v /\ a=b /\ c=y.
    Proof. exact (GuardFabric.unique io m q _ (chip s) GuardBus.reset es Routed.ground PowerInstance.edge eq_refl _ _ _ _ _ _ _ _). Qed.
    Hypothesis E:GuardPhase.executing t=true.
    Hypothesis I:GuardPhase.clean q t.
    Hypothesis B:Forall GuardStore.bounded es.
    Hypothesis L:Restriction.productive io m Peripheral.Idle PhysicalState.empty.
    Theorem total:exists ps u a c,interval ps u a c.
    Proof. exact (GuardEnd.total _ _ _ _ E I L (chip s) es B). Qed.
    Lemma trace ps u a c:interval ps u a c -> exists out,signals ps u a c out.
    Proof.
      intro H.
      destruct (proj2 (GuardFabric.behavior io t m q _ (chip s) GuardBus.reset es
        Routed.ground PowerInstance.edge eq_refl E I B L) _ _ _ _ H) as [out [W [C M]]].
      assert (N:out<>GuardTrace.Broken) by (intros K;rewrite K in M;exact M).
      assert (J:GuardStore.connections (hist ps)).
      { unfold GateBoot.pins,SiliconExecution.pins.
        rewrite (GateDialogue.reset _ _ GuardBus.reset _ Routed.ground PowerInstance.edge eq_refl).
        apply GuardStore.history. }
      exists out. exact (conj W (conj C (conj M (GuardEvents.replay _ _ E _ _ _ _ _ W N J _ _ I B eq_refl)))).
    Qed.
    Definition completed ps u a c (z:Closed.result Y):=
      let w:=advance s ps u in
      c=Some (Closed.status z) /\ a=Closed.state z /\
      (Closed.clocks z<=length es)%nat /\ run (Closed.clocks z)=Some z /\
      play io m (pause s Wait) es z w /\ GuardLink.committed t u (Closed.status z).
    Theorem finish ps u a c z:interval ps u a c -> result ps=Some z -> completed ps u a c z.
    Proof.
      intros H T. destruct (trace _ _ _ _ H) as [[|w|] [W [C [J P]]]];
        rewrite T in P;try discriminate. injection P as <-.
      destruct C as [-> [-> K]]. unfold completed. split;[reflexivity|]. split;[reflexivity|].
      change (Closed.conversation dev m Peripheral.Idle (hist ps) z) in J.
      split.
      - pose proof (Closed.size_min _ _ _ _ _ J) as F.
        pose proof (count _ _ _ _ _ _ _ W) as D. rewrite map_length in D.
        exact (Nat.le_trans _ _ _ F D).
      - split.
        + apply reproduce;[exact (FailStop.progress _ _ _ _ _ L)|].
          exists Sequential.cleared,ps. split;[exact GateDialogue.cold|].
          unfold GateBoot.pins,SiliconExecution.pins in J.
          now rewrite (GateDialogue.reset _ _ GuardBus.reset _ Routed.ground PowerInstance.edge eq_refl) in J.
        + split;[|exact K]. exists ps. exact (conj H (conj T eq_refl)).
    Qed.
    Definition expired ps u a (c:option N):=
      c=None /\ stopped (advance s ps u) /\ run (slots es)=None /\
      length (hist ps)=length es /\
      exists r l k log,GuardPhase.linked u t r /\ PacketState.represents r l /\
        (slots es<=k<=length es)%nat /\ Fragments.prefix dev m Peripheral.Idle (hist ps) k log a l.
    Theorem timeout ps u a c:interval ps u a c -> result ps=None -> expired ps u a c.
    Proof.
      intros H T. destruct (trace _ _ _ _ H) as [[|z|r b k log] [W [C [J P]]]];
        rewrite T in P;try discriminate;[contradiction|].
      destruct C as [-> [-> K]]. destruct J as [l [D F]].
      pose proof (GuardTrace.accounting _ _ _ _ _ _ _ W) as U.
      cbn [GuardTrace.useful] in U. unfold slots in *. rewrite map_length in U.
      split;[reflexivity|]. split.
      - apply (revoke (advance s ps u) t r K). intros A. rewrite A in E. discriminate.
      - split.
        + destruct (run (slots es)) as [z|] eqn:Z;[|reflexivity].
          unfold GateBoot.pins,SiliconExecution.pins in F.
          rewrite (GateDialogue.reset _ _ GuardBus.reset _ Routed.ground PowerInstance.edge eq_refl) in F.
          cbv beta in Z. rewrite <-GateDialogue.cold in Z.
          destruct (proj2 (Fragments.remaining _ _ _ _ _ _ _ _ _ F _ _ Z)) as [j [v [A [_ B0]]]].
          destruct j;[discriminate|]. unfold slots in A. lia.
        + split;[exact (eq_sym (proj1 U))|].
          exists r,l,k,log. exact (conj K (conj D (conj (proj2 U) F))).
    Qed.
    Theorem enough ps u a c j z:interval ps u a c ->
      run j=Some z -> (j<=slots es)%nat -> result ps=Some z.
    Proof.
      intros H R K.
      destruct (GuardEnd.execute io m _ _ E I _ _ R (chip s) es B K)
        as [rs [v [D [T _]]]]. destruct (unique _ _ _ _ _ _ _ _ H D) as [-> _]. exact T.
    Qed.
    Theorem precise ps u a c:length es=slots es -> interval ps u a c ->
      result ps=run (length es).
    Proof.
      intros F H. destruct (run (length es)) as [z|] eqn:R.
      - exact (enough _ _ _ _ _ _ H R ltac:(lia)).
      - destruct (result ps) as [z|] eqn:T;[|reflexivity].
        destruct (finish _ _ _ _ _ H T) as [_ [_ [K [D _]]]].
        pose proof (proj2 (fuel _ _ _ _ _ _ D) _ K) as A. cbv beta in R. congruence.
    Qed.
  End Circuit.
  Lemma always j:length (steady j)=slots (steady j).
  Proof.
    unfold slots,steady,GuardTrace.turns. rewrite map_repeat,repeat_length.
    induction j as [|j IH];[reflexivity|]. cbn [repeat filter length GuardPort.ready response GuardStore.noise]. now f_equal.
  Qed.
End Window.
