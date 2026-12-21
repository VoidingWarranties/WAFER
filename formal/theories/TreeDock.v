(* SPDX-License-Identifier: Apache-2.0 *)
(* Connect the indexed private store to both physical circuits.
   The two directions preserve every input and output, the internal
   guard state, the status code and the final staging decision. *)
From WAFER Require Export TreeCompute TreeHandoff TreeEchoPort.
From Coq Require Import List NArith PeanoNat Bool Lia.
Import ListNotations.
Module TreeDock.
  Import TreeBench.
  Local Open Scope N_scope.
  Local Opaque TreeGuardRun.latch TreeGuardRun.output TreeInit.start
    PowerModel.circuit TreeBudget.store TreeFast.limit TreeBoard.observed
    TreeFast.load TreeFast.usage Sequential.tick.
  Definition cap:=2^23.
  Definition policy (op n:N):=(op=?10) && ((n=?cap) || (n mod 65536=?0)).
  Definition collect:=TreeFast.choose policy.
  Definition device:=TreeFast.device policy cap.
  Definition initial xs n ys:=(TreeBus.empty,TreeFast.load (TreeInit.start xs n ys)).
  Definition bank:=(TreeBus.slots*TreeFast.state)%type.
  Local Notation related:=TreeFast.relate.
  Local Notation model:=(TreeQuota.memory collect cap).
  Theorem refines:RamPort.refines related device model.
  Proof. exact (TreeFast.implements policy cap). Qed.
  Theorem ready xs n ys:related (initial xs n ys) (TreeBoard.initial xs n ys).
  Proof. exact (conj eq_refl (TreeFast.loaded _)). Qed.
  Theorem record a b h f i v:related a b ->
    let out:=TreeEchoPort.request model b h f i v in
    let '(u,x,w):=TreeEchoPort.service device a h f i v in
    related u (TreeGuardPort.state out) /\
    TreeGuardPort.Pins true x w=TreeGuardPort.pins out /\ w<2^64.
  Proof. exact (TreeEchoPort.transaction _ _ _ refines _ _ _ _ _ _). Qed.
  Section Circuit.
    Context (xs:list N) (n:N) (ys:list N).
    Local Notation fast:=(initial xs n ys).
    Local Notation slow:=(TreeBoard.initial xs n ys).
    Local Notation connected:=(TreeHandoff.wire collect cap xs n ys).
    Local Notation response:=(TreeFinish.observed xs n ys).
    Definition wire s es:=TreeGuardFabric.circuit device fast (board (armed s))
      PowerModel.circuit (chip (stage s)) TreeGuardBus.reset es.
    Theorem forward s es ps u a c:wire s es ps u a c ->
      exists b,connected s es ps u b c /\ related a b.
    Proof.
      intro W. exact (TreeRamLink.forward _ _ _ refines _ _ _ _ _ _ _ W slow (ready _ _ _)).
    Qed.
    Theorem reverse s es ps u b c:connected s es ps u b c ->
      exists a,wire s es ps u a c /\ related a b.
    Proof.
      intro W. exact (TreeRamLink.reverse _ _ _ refines _ _ _ _ _ _ _ W fast (ready _ _ _)).
    Qed.
    Definition verdict s es v:=exists ps u a c,
      wire s es ps u a (Some c) /\ response a c=v.
    Definition grants s es g v:=exists ps u a c,
      wire s es ps u a (Some c) /\ response a c=TreeStage.Admit g /\
        v=approved (TreeHandoff.ended s ps u) (HostModule.file g).
    Theorem same s es ps u c v:
      (exists a,wire s es ps u a (Some c) /\ response a c=v) <->
      (exists b,connected s es ps u b (Some c) /\ TreeBoard.observed xs n ys b c=v).
    Proof.
      split;intros [m [W <-]].
      - destruct (forward _ _ _ _ _ _ W) as [b [C E]].
        exists b. split;[exact C|symmetry;exact (TreeFinish.consistent _ _ _ _ _ _ E)].
      - destruct (reverse _ _ _ _ _ _ W) as [a [C E]].
        exists a. split;[exact C|exact (TreeFinish.consistent _ _ _ _ _ _ E)].
    Qed.
    Theorem grant s es g v:grants s es g v <->
      TreeHandoff.grants collect cap xs n ys s es g v.
    Proof.
      split;intros [ps [u [m [c [W [D H]]]]]].
      - destruct (proj1 (same s es ps u c (TreeStage.Admit g)) (ex_intro _ m (conj W D))) as [b [C E]].
        exists ps,u,b,c. exact (conj C (conj E H)).
      - destruct (proj2 (same s es ps u c (TreeStage.Admit g)) (ex_intro _ m (conj W D))) as [a [C E]].
        exists ps,u,a,c. exact (conj C (conj E H)).
    Qed.
    Definition measure fuel:=TreeCompute.scan policy cap xs n ys (N.to_nat fuel).
    Theorem exact fuel k ws:TreeInit.input xs n ys ->
      (measure fuel=Some (k,ws) <->
        k<=fuel /\ ws=Request.prepare (xs,n,ys) /\
        exists b,TreeBudget.accepted collect cap k (TreeInit.start xs n ys) b).
    Proof.
      intro X. unfold measure. rewrite TreeCompute.exact by exact X. now rewrite N2Nat.id.
    Qed.
  End Circuit.
End TreeDock.
