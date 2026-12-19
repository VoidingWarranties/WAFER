(* SPDX-License-Identifier: Apache-2.0 *)
(* A check of one finite run. The measured count also supplies a
   sufficient service schedule for the powered core and physical guard.
   No scheduling, byte decoding or heap witnesses are trusted. *)
From Sable Require Export ArenaProof ArenaStamp PanelExamples.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations TreeBench.
Module ArenaTrial.
  Import ArenaStamp.
  Local Open Scope N_scope.
  Local Opaque PowerModel.circuit TreeGuardRun.output TreeGuardRun.latch
    TreeHandoff.wire TreeBoard.observed TreeDock.wire TreeFinish.observed
    GateDialogue.history TreeProfile.space TreeDelivery.cycles TreeInit.start
    Request.prepare Compact.predict CatalogBytes.decode.
  Local Notation cap:=TreeProfile.cap.
  Local Notation gc:=TreeProfile.collect.
  Local Notation cycles:=TreeDelivery.cycles.
  Local Notation accept:=TreeStage.Admit.
  Theorem image:firmware=TreeImage.firmware.
  Proof. reflexivity. Qed.
  Definition rating v:=match v with
    | accept _=>1
    | TreeStage.Reject r=>1+Receipt.code r
    | _=>0 end.
  Section Instance.
    Context (xs:list N) (n:N) (ys:list N).
    Definition grade:=match CatalogBytes.decode n ys with
      | Some e=>TreeStage.expected e xs (Compact.predict e Receipt.cap xs)
      | None=>TreeStage.BadCatalog end.
    Theorem expected:grade=TreePilot.verdict xs n ys.
    Proof.
      destruct (TreeDelivery.complete xs n ys) as [_ [_ [_ [_ [k [z [_ [_ [_ [Y _]]]]]]]]]].
      unfold grade,TreePilot.verdict. rewrite <-(TreeStage.exact _ _ _ _ Y).
      exact (TreeStage.delivered _ _ _ _ _ Y).
    Qed.
    Lemma decision v:grade=v <-> TreeStage.decision xs n ys v.
    Proof. rewrite expected. apply TreePilot.exact. Qed.
    Definition funded k:=exists a,TreeBudget.accepted gc cap k (TreeInit.start xs n ys) a.
    Definition duration k:=TreeProfile.space xs n ys /\
      (exists z,TreeQuota.engine gc cap (TreeInit.start xs n ys) (cycles k) z /\
        Closed.status z=0 /\ N.of_nat (Closed.clocks z)=242+704*k).
    Section Layout.
      Context (b:RouteScene.floor) (R:Contact.piece->Contact.piece->Prop).
      Local Notation terminal:=(PanelStartup.terminal b R xs n ys).
      Local Notation account:=(PanelStartup.account b R xs n ys).
      Local Notation wire:=(TreeDock.wire xs n ys).
      Local Notation boot:=(PanelBoot.boot b R xs n ys).
      Definition witnessed s es:=account s es /\
        (forall ps u a c l,boot s es ps u a c l -> c=Some 0) /\
        (forall v,terminal s es v <-> grade=v).
      Definition physical k:=duration k /\ (forall s es,served (cycles k) es -> witnessed s es) /\
        (forall s,terminal s (steady (cycles k)) grade).
      Hypothesis B:RouteScene.read b.
      Hypothesis H:Connectivity.interpretation R.
      Hypothesis I:TreeProfile.input xs n ys.
      Theorem replay k:funded k -> physical k.
      Proof.
        intros [a T].
        assert (S0:TreeProfile.space xs n ys) by now exists k,a.
        destruct (TreeQuota.certified _ _ _ _ _ T) as [z [E [[Z _] J]]].
        split;[split;[exact S0|exists z;exact (conj E (conj Z J))]|].
        assert (A:forall s es,served (cycles k) es -> witnessed s es).
        { intros s es [L K].
          destruct (TreeTerminal.fair gc cap xs n ys (board (armed s)) (chip (stage s))
            es _ _ E (TreeHandoff.start s) L K) as [[ps [u W]] U].
          rewrite Z in W,U.
          destruct (TreeDock.reverse xs n ys _ _ _ _ _ _ W) as [m [P _]].
          destruct (TreeResult.finish _ _ _ I) as [j Y].
          split;[exact (PanelStartup.accounted _ _ _ _ _ B H I _ _ L (proj1 (Y s es L)))|].
          split.
          - intros qs q r c l D.
            pose proof (proj1 (PanelBoot.exact _ _ _ _ _ B H _ _ _ _ _ _)
              (ex_intro _ l D)) as F.
            destruct (TreeDock.forward _ _ _ _ _ _ _ _ _ F) as [d [V _]].
            exact (U _ _ _ _ V).
          - intro v. rewrite (PanelStartup.same _ _ _ _ _ B H I _ _ _ L),decision.
            split.
            + intros [qs [q [r [c [D X]]]]].
              destruct (TreeResult.result _ _ _ I _ _ _ _ _ _ L D) as [_ [[_ [_ [G _]]] _]].
              destruct (proj1 (G _) X) as [[_ V]|[N _]];[exact V|contradiction].
            + intro X. exists ps,u,m,0. split;[exact P|].
              destruct (TreeResult.result _ _ _ I _ _ _ _ _ _ L P) as [_ [[_ [_ [G _]]] _]].
              exact (proj2 (G _) (or_introl (conj S0 X))). }
        split;[exact A|]. intro s.
        exact (proj2 (proj2 (proj2 (A s _ (available _))) grade) eq_refl).
      Qed.
    End Layout.
  End Instance.
  Definition input t:=TreeExamples.short (code t) && (imports t<?2^32) &&
    TreeExamples.short (entries t).
  Definition outcome t:=grade (code t) (imports t) (entries t).
  Definition assess t:=input t && (0<?verdict t) && (rating (outcome t)=?verdict t).
  Definition valid t:=TreeProfile.input (code t) (imports t) (entries t) /\
    0<verdict t /\ rating (outcome t)=verdict t /\
    TreeStage.decision (code t) (imports t) (entries t) (outcome t).
  Definition good b R t:=valid t /\ physical (code t) (imports t) (entries t) b R (moves t).
  Lemma within t:timed t -> funded (code t) (imports t) (entries t) (moves t).
  Proof. unfold timed,test. rewrite image. apply ArenaProof.bounded. Qed.
  Lemma classified t:assess t=true -> valid t.
  Proof.
    unfold assess,input. rewrite !andb_true_iff,!N.ltb_lt,N.eqb_eq.
    intros [[[[X A] Y] P] D].
    refine (conj (conj (TreeExamples.blob _ X) (conj A (TreeExamples.blob _ Y)))
      (conj P (conj D _))). now apply decision.
  Qed.
  Definition checked t:=timed t /\ valid t.
  Lemma batch ts:Forall timed ts -> Forall (fun t=>assess t=true) ts -> Forall checked ts.
  Proof.
    rewrite !Forall_forall. intros T V t K. exact (conj (T t K) (classified _ (V t K))).
  Qed.
  Theorem certify ts:Forall timed ts -> forallb assess ts=true -> Forall checked ts.
  Proof. rewrite forallb_forall. intros T V. apply batch;[exact T|now apply Forall_forall]. Qed.
  Theorem layout b R:RouteScene.read b -> Connectivity.interpretation R ->
    forall ts,Forall checked ts -> Forall (good b R) ts.
  Proof.
    intros B H ts. rewrite !Forall_forall. intros X t K. destruct (X t K) as [T V].
    exact (conj V (replay _ _ _ _ _ B H (proj1 V) _ (within _ T))).
  Qed.
  Definition released ts:=TreeGuardEnd.physical /\ EndToEnd.firmware /\
    exists b,MetalProof.package b /\
      Forall (good b (fun p q=>Contact.possible p q=true)) ts /\
      forall R,Connectivity.interpretation R -> ReleaseProof.implements b R /\ Forall (good b R) ts.
  Theorem route ts:Forall checked ts -> released ts.
  Proof.
    intros C. destruct ReleaseProof.sable as [X [F [b [M [_ A]]]]].
    split;[exact X|]. split;[exact F|]. exists b. split;[exact M|].
    split;[exact (layout _ _ (proj1 M) Connectivity.possible_interpretation ts C)|].
    intros R H. exact (conj (A _ H) (layout _ _ (proj1 M) H ts C)).
  Qed.
End ArenaTrial.
