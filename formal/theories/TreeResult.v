(* SPDX-License-Identifier: Apache-2.0 *)
(* Interpret every prefix of a boot using the indexed bank.  The
   output stream is exposed before the host chooses an import store. *)
From Sable Require Export TreeRunner EndToEnd.
From Coq Require Import List NArith Bool Lia.
Import ListNotations.
Module TreeResult.
  Import TreeBench.
  Local Open Scope N_scope.
  Local Opaque TreeInit.start TreeFinish.restore TreeBoard.observed
    TreeDock.wire TreeHandoff.wire TreeGuardRun.latch TreeGuardRun.output
    TreeArena.usage PowerModel.circuit Request.prepare.
  Local Notation gc:=TreeProfile.collect.
  Local Notation cap:=TreeProfile.cap.
  Definition stream (a:TreeDock.bank):=TreeStage.output (TreeFinish.restore (snd a)).
  Section Program.
    Context (xs:list N) (n:N) (ys:list N).
    Local Notation trace:=(TreeDock.wire xs n ys).
    Local Notation raw:=(Request.prepare (xs,n,ys)).
    Local Notation observed:=(TreeFinish.observed xs n ys).
    Local Notation space:=(TreeProfile.space xs n ys).
    Local Notation possible:=(TreeProfile.permitted xs n ys).
    Local Notation outcome:=(TreeDock.verdict xs n ys).
    Local Notation model:=(TreeSystem.verdict gc cap xs n ys).
    Definition completed a c:=
      (space <-> c=0) /\ (~space <-> c=10) /\
      (forall v,observed a c=v <-> possible v) /\
      (c=0 -> TreeBus.x0 (fst a)=0 /\ stream a=Some raw) /\
      (c=10 -> exists b q,TreeFast.relate a b /\ TreeQuota.denied gc cap b q).
    Definition closing v a c:=match observed a c with
      | TreeStage.Admit g=>c=0 /\ TreeStage.grant_evidence xs n ys g /\
          TreeHandoff.unsealed v g
      | _=>TreeHandoff.locked v end.
    Definition accounted s es:=started s /\
      (exists ps u a c,trace s es ps u a c) /\
      (forall ps u a,trace s es ps u a None ->
        exists r,TreeGuardPhase.linked u Handoff.Boot r) /\
      (forall ps u a c,trace s es ps u a (Some c) ->
        TreeGuardLink.committed Handoff.Boot u c /\
        completed a c /\ closing (TreeHandoff.ended s ps u) a c).
    Lemma verdict s es v:outcome s es v <-> model s es v.
    Proof.
      split;intros [ps [u [a [c [G E]]]]].
      - destruct (TreeDock.forward _ _ _ _ _ _ _ _ _ G) as [b [R K]].
        exists ps,u,b,c. split;[exact R|]. now rewrite <-(TreeFinish.consistent _ _ _ _ _ _ K).
      - destruct (TreeDock.reverse _ _ _ _ _ _ _ _ _ G) as [b [R K]].
        exists ps,u,b,c. split;[exact R|]. now rewrite (TreeFinish.consistent _ _ _ _ _ _ K).
    Qed.
    Hypothesis X:TreeProfile.input xs n ys.
    Theorem result s es ps u a c:TreeHandoff.bounded es -> trace s es ps u a (Some c) ->
      TreeGuardLink.committed Handoff.Boot u c /\ completed a c /\
        closing (TreeHandoff.ended s ps u) a c.
    Proof.
      intros B T. destruct (TreeDock.forward _ _ _ _ _ _ _ _ _ T) as [b [W K]].
      destruct (TreeHandoff.finished gc cap _ _ _ (proj1 (TreeProfile.start _ _ _ X))
        _ _ _ _ _ _ B W) as [_ [C [[F _] H]]].
      pose proof (TreeFinish.consistent xs n ys a b c K) as L.
      split;[exact C|]. split.
      - unfold completed. rewrite L.
        destruct (TreeProfile.classify _ _ _ X _ _ _ _ _ _ B W) as [I [J Y]].
        refine (conj I (conj J (conj Y _))).
        destruct F as [[-> [U Z]]|[-> [q D]]].
        + split;[intros _|discriminate]. unfold stream.
          rewrite (proj1 K),(TreeFinish.exact _ _ (proj2 K)),(TreeRead.exact _ _ Z).
          exact (conj U (TreeStage.complete _)).
        + split;[discriminate|intros _]. exists b,q. now split.
      - unfold closing,TreeHandoff.result in *. rewrite L.
        destruct (TreeBoard.observed _ _ _ _ _);[exact H|exact (proj2 (proj2 H))..].
    Qed.
    Lemma progress s es:TreeHandoff.bounded es ->
      TreeSystem.accounted gc cap xs n ys s es -> accounted s es.
    Proof.
      intros B [S0 [[ps [u [b [c W]]]] [R _]]].
      split;[exact S0|]. split.
      - destruct (TreeDock.reverse xs n ys s es ps u b c W) as [a [P _]].
        now exists ps,u,a,c.
      - split;[|intros;eapply result;eassumption].
        intros qs v a Q. destruct (TreeDock.forward _ _ _ _ _ _ _ _ _ Q) as [r [V _]].
        exact (R _ _ _ V).
    Qed.
    Theorem finish:exists k,forall s es,TreeHandoff.bounded es ->
      accounted s es /\
      (served k es ->
        (forall ps u a c,trace s es ps u a c -> c<>None) /\
        (exists ps u a c,trace s es ps u a (Some c)) /\
        (forall v,outcome s es v <-> possible v)).
    Proof.
      destruct (TreeProfile.total _ _ _ X) as [k J].
      exists k. intros s es B. destruct (J s es B) as [H L].
      pose proof (progress _ _ B H) as A. split;[exact A|]. intro E.
      destruct (L E) as [R K].
      assert (T:forall ps u a c,trace s es ps u a c -> c<>None).
      { intros ps u a c P. destruct (TreeDock.forward _ _ _ _ _ _ _ _ _ P) as [b [U _]].
        exact (R _ _ _ _ U). }
      split;[exact T|]. split.
      - destruct A as [_ [[ps [u [a [c W]]]] _]].
        destruct c as [c|];[now exists ps,u,a,c|contradiction (T _ _ _ _ W eq_refl)].
      - intro v. now rewrite verdict.
    Qed.
  End Program.
End TreeResult.
