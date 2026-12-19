(* SPDX-License-Identifier: Apache-2.0 *)
(* Arbitrary external host and pre-existing objects. The input catalog
   describes this store at boot and remains frozen until commit. No guest
   data are published from a partial, rejected or failed transaction. *)
From Sable Require Export TreeClient TreeClientCalls.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module TreeEnvironment.
  Import TreeBench.
  Local Open Scope N_scope.
  Local Opaque PowerModel.circuit TreeDock.wire TreeResult.stream
    TreeGuardRun.latch TreeGuardRun.output TreeInit.start Request.prepare.
  Section Profile.
    Context {hf:eqtype.Equality.type} (h:host hf).
    Local Notation X:=(eqtype.Equality.sort (host_state h)).
    Context (x:X) (s:store_record (eqtype.Equality.sort hf)) (d:Catalog.directory)
      (e:Claims.env) (xs:list N) (n:N) (ys:list N).
    Local Notation raw:=(Request.prepare (xs,n,ys)).
    Local Notation read:=(TreeClient.read s d e xs).
    Local Notation permits:=(TreeClient.permits s d e xs h).
    Local Notation space:=(TreeProfile.space xs n ys).
    Local Notation wire:=(TreeDock.wire xs n ys).
    Local Notation ended:=TreeHandoff.ended.
    Definition decision a (c:N):=if c=?0 then
      match TreeResult.stream a with Some ws=>read ws|None=>None end else None.
    Definition commit a c:=match decision a c with
      | Some v=>Install.commit s v
      | None=>s end.
    Definition runs q b is es vs u:=
      forall (imports:bool) (Y:Type) (pack:X->Snapshot.store->Y)
        (unpack:Y->Snapshot.store) (replace:Y->Snapshot.store->Y) (io:Peripheral.port Y),
        Deploy.fits imports s xs b is vs ->
        Session.available h pack unpack replace io s xs b is vs u imports ->
        TreeClientCalls.contract h pack unpack replace io s xs b is es vs u x imports q.
    Definition application q a c:=
      match decision a c with
      | None=>c=10 /\ ~space /\ commit a c=s /\ TreeHandoff.locked q
      | Some (Install.Failed r)=>c=0 /\ permits (Install.Failed r) /\
          commit a c=s /\ TreeHandoff.locked q
      | Some (Install.Success b is es vs z)=>c=0 /\ permits (Install.Success b is es vs z) /\
          commit a c=Instantiate.after s (Binary.ast b) vs /\
          TreeHandoff.unsealed q (HostModule.Guest xs e b is es vs) /\
          runs (approved q b) b is es vs (commit a c)
      end.
    Hypothesis I:TreeProfile.input xs n ys.
    Hypothesis C:CatalogBytes.decode n ys=Some e.
    Hypothesis K:Claims.synced s d e.
    Lemma classification a c:TreeResult.completed xs n ys a c ->
      (decision a c=None <-> ~space) /\
      (forall v,decision a c=Some v <-> space /\ permits v).
    Proof.
      intros [A [B [_ [D _]]]]. unfold decision.
      destruct (N.eq_dec c 0) as [->|L].
      - rewrite (proj2 (D eq_refl)).
        change ((read raw=None <-> ~space) /\ (forall v,read raw=Some v <-> space /\ permits v)).
        destruct (TreeClient.defined s d e xs h x n ys C K) as [w [U _]].
        pose proof (proj2 A eq_refl) as G.
        split;[split;[congruence|tauto]|]. intro v.
        rewrite (TreeClient.complete s d e xs h x n ys C K). tauto.
      - rewrite (proj2 (N.eqb_neq _ _) L). split;[tauto|].
        intro v. split;[discriminate|tauto].
    Qed.
    Lemma ready q b is es vs z:
      TreeGuardLink.committed Handoff.Boot (board q) 0 ->
      permits (Install.Success b is es vs z) ->
      TreeHandoff.unsealed q (HostModule.Guest xs e b is es vs) /\
      runs (approved q b) b is es vs (Instantiate.after s (Binary.ast b) vs).
    Proof.
      intros T V.
      pose proof (TreeHandoff.accept q (HostModule.Guest xs e b is es vs) T) as Q.
      split;[exact Q|]. intros imports Y pack unpack replace io F A.
      pose proof (TreeClient.success s d e xs h x _ _ _ _ _ V) as G.
      destruct V as [us [_ [_ ->]]]. unfold Instantiate.built in G.
      destruct (Deploy.prepare h x imports _ _ _ _ _ _ _ _ _ _ _ _ G F)
        as [_ [W [_ [_ [_ [_ [_ [_ D]]]]]]]].
      exact (TreeClientCalls.correct h pack unpack replace io s xs b is es vs _ x imports _
        W F D A (proj2 Q)).
    Qed.
    Theorem observed y es ps u a c:TreeHandoff.bounded es -> wire y es ps u a (Some c) ->
      application (ended y ps u) a c /\
      (forall v,decision a c=Some v <-> space /\ permits v).
    Proof.
      intros B R. destruct (TreeResult.result _ _ _ I _ _ _ _ _ _ B R) as [H [L _]].
      destruct (classification _ _ L) as [N V]. split;[|exact V].
      unfold application,commit. destruct (decision a c) as [[r|b is ex vs z]|] eqn:E.
      - destruct (proj1 (V _) eq_refl) as [U G].
        exact (conj (proj1 (proj1 L) U) (conj G (conj eq_refl (TreeHandoff.deny (ended y ps u) c H)))).
      - destruct (proj1 (V _) eq_refl) as [U G]. pose proof (proj1 (proj1 L) U) as Z. subst c.
        pose proof (ready (ended y ps u) _ _ _ _ _ H G) as P.
        split;[reflexivity|]. split;[exact G|].
        destruct G as [us [_ [_ ->]]]. exact (conj eq_refl P).
      - pose proof (proj1 N eq_refl) as U.
        exact (conj (proj1 (proj1 (proj2 L)) U) (conj U (conj eq_refl (TreeHandoff.deny (ended y ps u) c H)))).
    Qed.
    Definition profile:=exists k,forall y es,TreeHandoff.bounded es ->
      (exists ps u a c,wire y es ps u a c) /\
      (forall ps u a,wire y es ps u a None ->
        exists r,TreeGuardPhase.linked u Handoff.Boot r) /\
      (forall ps u a c,wire y es ps u a (Some c) -> application (ended y ps u) a c) /\
      (served k es ->
        (forall ps u a c,wire y es ps u a c -> c<>None) /\
        (forall v,(exists ps u a c,wire y es ps u a (Some c) /\ decision a c=Some v) <->
          space /\ permits v)).
    Theorem correct:profile.
    Proof.
      destruct (TreeResult.finish _ _ _ I) as [k T]. exists k.
      intros y es B. destruct (T y es B) as [[_ [W [P _]]] R].
      split;[exact W|]. split;[exact P|]. split.
      - intros ps u a c E. exact (proj1 (observed _ _ _ _ _ _ B E)).
      - intro D. destruct (R D) as [Q [[ps [u [a [c E]]]] _]].
        split;[exact Q|]. intro v. split.
        + intros [qs [t [b [j [U V]]]]]. exact (proj1 (proj2 (observed _ _ _ _ _ _ B U) v) V).
        + intro V. exists ps,u,a,c. split;[exact E|].
          exact (proj2 (proj2 (observed _ _ _ _ _ _ B E) v) V).
    Qed.
  End Profile.
End TreeEnvironment.
