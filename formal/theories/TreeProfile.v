(* SPDX-License-Identifier: Apache-2.0 *)
(* Fixed finite evaluator profile. A reference word is a node index.
   Root zero is included. Collection is tested before each allocation. *)
From Sable Require Export TreePeak TreeSystem.
From Coq Require Import List NArith Bool Lia.
Import ListNotations.
Module TreeProfile.
  Local Open Scope N_scope.
  Import TreeBench.
  Local Opaque TreeInit.start TreeArena.usage TreeBoard.observed
    TreeHandoff.wire TreeGuardRun.restore TreeGuardRun.output TreeGuardRun.latch.
  Definition cap:=2^23.
  Definition collect (op:N) (a:TreeArena.arena):=
    let n:=TreeArena.size a in (op=?10) && ((n=?cap) || (n mod 65536=?0)).
  Definition input xs (n:N) ys:=BootMemory.blob xs /\ n<2^32 /\ BootMemory.blob ys.
  Definition space xs n ys:=TreeTerminal.fits collect cap xs n ys.
  Definition permitted xs n ys v:=
    (space xs n ys /\ TreeStage.decision xs n ys v) \/
      (~space xs n ys /\ v=TreeStage.Fault).
  Lemma octets xs n ys:input xs n ys -> TreeInit.input xs n ys.
  Proof. intros [[_ X] [N [_ Y]]]. exact (conj X (conj N Y)). Qed.
  Theorem start xs n ys:input xs n ys ->
    TreeArena.relates (TreeInit.start xs n ys) (TreeImage.initial xs n ys) /\
      TreeArena.usage (TreeInit.start xs n ys)<=cap.
  Proof.
    intro I. destruct (TreeInit.certified _ _ _ (octets _ _ _ I)) as [R B].
    split;[exact R|]. unfold cap,TreeInit.cost in *.
    destruct I as [[X _] [_ [Y _]]]. unfold BootMemory.limit in X,Y. lia.
  Qed.
  Section Loader.
    Context (xs:list N) (n:N) (ys:list N).
    Hypothesis I:input xs n ys.
    Local Notation wire:=(TreeHandoff.wire collect cap xs n ys).
    Local Notation observed:=(TreeBoard.observed xs n ys).
    Local Notation produced:=(TreeSystem.verdict collect cap xs n ys).
    Theorem classify s es ps u m c:TreeHandoff.bounded es -> wire s es ps u m (Some c) ->
      (space xs n ys <-> c=0) /\ (~space xs n ys <-> c=10) /\
      (forall v,observed m c=v <-> permitted xs n ys v).
    Proof.
      intros B W. destruct (start _ _ _ I) as [R K].
      pose proof (TreePeak.exact collect cap xs n ys (board (armed s)) (chip (stage s))
        es ps u m c R K (TreeHandoff.start s) B W) as F.
      change (space xs n ys <-> c=0) in F.
      destruct (TreeHandoff.finished _ _ _ _ _ R _ _ _ _ _ _ B W)
        as [_ [_ [[J [_ [A H]]] _]]].
      split;[exact F|]. split.
      - destruct J as [[L _]|[L _]];intuition congruence.
      - intro v. unfold permitted. destruct (N.eq_dec c 0) as [E|E].
        + rewrite (A E v). tauto.
        + rewrite (H E). split;[intros <-;tauto|]. intuition congruence.
    Qed.
    Theorem total:exists k,forall s es,TreeHandoff.bounded es ->
      TreeSystem.accounted collect cap xs n ys s es /\
      (served k es ->
        (forall ps u m c,wire s es ps u m c -> c<>None) /\
        (forall v,produced s es v <-> permitted xs n ys v)).
    Proof.
      destruct (TreeSystem.complete collect cap _ _ _ (octets _ _ _ I)) as [k T].
      exists k. intros s es B. destruct (T s es B) as [V P]. split;[exact V|].
      intro D. destruct (P D) as [[w [ps [u [m [c [W _]]]]]] [N _]].
      split;[exact N|]. intro v. split.
      - intros [qs [t [a [d [U G]]]]].
        exact (proj1 (proj2 (proj2 (classify _ _ _ _ _ _ B U)) v) G).
      - intro G. exists ps,u,m,c. split;[exact W|].
        exact (proj2 (proj2 (proj2 (classify _ _ _ _ _ _ B W)) v) G).
    Qed.
    Theorem cold:exists k,forall s,
      exists ps u m c,wire s (steady k) ps u m (Some c) /\
        (forall v,observed m c=v <-> permitted xs n ys v).
    Proof.
      destruct total as [k T]. exists k. intro s.
      pose proof (available k) as P.
      destruct (proj1 (T s _ (proj1 P))) as [_ [[ps [u [m [code W]]]] _]].
      destruct code as [c|].
      - exists ps,u,m,c. split;[exact W|]. exact (proj2 (proj2 (classify _ _ _ _ _ _ (proj1 P) W))).
      - contradiction (proj1 (proj2 (T s _ (proj1 P)) P) _ _ _ _ W eq_refl).
    Qed.
  End Loader.
End TreeProfile.
