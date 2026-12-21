(* SPDX-License-Identifier: Apache-2.0 *)
(* The deployed digital profile. The reference trace starts at the
   untrusted bytes, passes through the declarative loader verdict, and
   uses the unrestricted store. The implementation trace contains the
   powered processor, the evaluator firewall and the indexed port. *)
From WAFER Require Export TreePending TreeProfile.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module EndToEnd.
  Local Open Scope N_scope.
  Import HostModule TreeBench.
  Local Opaque TreeGuardRun.output TreeGuardRun.latch TreeInit.start
    PowerModel.circuit TreeHandoff.wire TreeBoard.observed EchoGuest.model.
  Local Notation gc:=TreeProfile.collect.
  Local Notation cap:=TreeProfile.cap.
  Local Notation boot:=TreeWasm.guest.
  Definition firmware:=
    Install.accepted TreeHost.service (initial boot) (directory boot)
      Receipt.cap TreeWasm.binary (file boot) (imports boot)
      (exports boot) (bindings boot) TreeHost.built.
  Section Bytes.
    Context (xs:list N) (n:N) (ys:list N).
    Local Notation env_ok:=(TreeProfile.input xs n ys).
    Local Notation grant:=(TreeHandoff.grants gc cap xs n ys).
    Local Notation generation:=(TreeSystem.generation gc cap xs n ys).
    Local Notation decision:=(TreeProfile.permitted xs n ys).
    Local Notation evidence:=(TreeStage.grant_evidence xs n ys).
    Local Notation messages:=EchoCheck.output.
    Definition loader:=
      TreeImage.seed TreeImage.firmware xs n ys=Some (TreeImage.initial xs n ys) /\
      TreeLoop.runs (TreeImage.initial xs n ys) (TreeImage.final (Request.prepare (xs,n,ys))).
    Definition response g rs:=
      decision (TreeStage.Admit g) /\
      exists ts,GuestReplay.series g true None ts /\ map messages ts=rs.
    Definition realized s es d g rs last:=exists v ts,
      grant s es g v /\ TreeEchoWire.live g d O None v ts last /\
      map messages ts=rs /\ TreeGuest.stream g None v rs last.
    Definition correctness:=forall s es g rs last,generation s es g rs last ->
      response g rs /\ Forall TreeEffects.allowed rs /\
      TreeSystem.specification xs n ys g rs last /\
      (TreeSystem.ordinary rs=true -> TreeSystem.permitted xs n ys g rs last).
    Definition open_calls:=forall s es g v rs prev q cmd a ds,
      TreeHandoff.bounded es -> grant s es g v ->
      TreePending.chain g None v rs prev q -> TagChoice.permits g prev cmd a ->
      Forall TreeGuardStore.bounded ds ->
      evidence g /\
      (exists ps u b c,TreeOpen.wire g prev a q ds ps u b c) /\
      (forall ps u b c,TreeOpen.wire g prev a q ds ps u b c ->
         TreePending.answer xs n ys g rs prev q cmd a ds ps u b c).
    Definition executions:=exists k,forall s es,TreeHandoff.bounded es ->
      TreeSystem.accounted gc cap xs n ys s es /\
      (served k es ->
        (forall ps u b c,TreeHandoff.wire gc cap xs n ys s es ps u b c -> c<>None) /\
        (forall v,TreeSystem.verdict gc cap xs n ys s es v <-> decision v) /\
        forall d,TreeBenchCalls.fair d -> forall g rs,
          ((exists last,generation s es g rs last) <-> response g rs) /\
          (response g rs -> exists last,realized s es d g rs last)).
    Hypothesis X:env_ok.
    Local Notation W:=(TreeProfile.octets _ _ _ X).
    Theorem sound:correctness.
    Proof.
      intros s es g rs last T.
      split;[|exact (conj (TreeSystem.statuses _ _ _ _ _ W _ _ _ _ _ T)
        (conj (TreeSystem.refine _ _ _ _ _ W _ _ _ _ _ T)
        (TreeSystem.reduces _ _ _ _ _ W _ _ _ _ _ T)))].
      destruct T as [B [v [G H]]].
      destruct (TreeHandoff.granted _ _ _ _ _ (proj1 (TreeProfile.start _ _ _ X))
        _ _ _ _ B G) as [[R _] Q].
      split.
      - destruct G as [ps [u [m [c [C [D _]]]]]].
        exact (proj1 (proj2 (proj2 (TreeProfile.classify _ _ _ X _ _ _ _ _ _ B C)) _) D).
      - destruct (TreeGuest.decode _ _ _ _ _ R H None I) as [ts [J E]].
        exists ts. split;[|exact E].
        exact (proj1 (TreeEffects.observed _ _ _ _ _ _ R J Q I _ _ (EchoHistory.initial _ R))).
    Qed.
    Theorem complete:executions.
    Proof.
      destruct (TreeProfile.total _ _ _ X) as [k Y].
      exists k. intros s es B. destruct (Y s es B) as [A P].
      split;[exact A|]. intro D. destruct (P D) as [N V].
      split;[exact N|]. split;[exact V|]. intros d F g rs.
      assert (L:response g rs -> exists last,realized s es d g rs last).
      { intros [U [ts [J <-]]].
        destruct (proj2 (V _) U) as [ps [u [m [c [C Z]]]]].
        set (v:=approved (TreeHandoff.ended s ps u) (file g)).
        assert (G:grant s es g v)
          by (exists ps,u,m,c;exact (conj C (conj Z eq_refl))).
        destruct (TreeHandoff.granted _ _ _ _ _ (proj1 (TreeProfile.start _ _ _ X))
          _ _ _ _ B G) as [[R _] Q].
        pose proof (GuestReplay.realize _ _ R J) as E.
        destruct (TreeEchoWire.physical _ _ _ _ E d F O v Q) as [last [H _]].
        exists last,v,ts. split;[exact G|].
        split;[exact (TreeEchoWire.implement _ _ _ _ _ _ _ R H None I)|].
        split;[reflexivity|]. exact (TreeGuest.encode _ _ _ _ _ R F E O None _ _ eq_refl I H). }
      split;[|exact L]. split.
      - intros [last T]. exact (proj1 (sound _ _ _ _ _ T)).
      - intro H. destruct (L H) as [last [v [ts [G [_ [_ T]]]]]].
        exists last. split;[exact B|]. exists v. exact (conj G T).
    Qed.
    Theorem partial:open_calls.
    Proof.
      intros s es g v rs prev q cmd a ds.
      exact (TreePending.system gc cap _ _ _ s es g v rs prev q cmd a ds W).
    Qed.
    Theorem implementation:loader /\ correctness /\ open_calls /\ executions.
    Proof.
      split;[|exact (conj sound (conj partial complete))].
      destruct (TreeDelivery.complete xs n ys) as [_ [_ [P [T _]]]]. exact (conj P T).
    Qed.
  End Bytes.
  Theorem wafer:TreeGuardEnd.physical /\ firmware /\
    forall xs n ys,TreeProfile.input xs n ys ->
      loader xs n ys /\ correctness xs n ys /\ open_calls xs n ys /\ executions xs n ys.
  Proof.
    exact (conj TreeGuardEnd.exact (conj TreeHost.admitted implementation)).
  Qed.
End EndToEnd.
