(* SPDX-License-Identifier: Apache-2.0 *)
(* Keep the installer's original address space. The same trajectory
   includes the approval or refusal and, if applicable, the start and
   all export invocations. *)
From Sable Require Export PanelStartup PanelClient.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display TreeBench.
Module PanelEnvironment.
  Local Open Scope N_scope.
  Local Opaque TreeGuardRun.latch TreeGuardRun.output TreeGuardLink.connected
    GateDialogue.history PowerModel.circuit TreeDock.wire TreeFinish.observed
    TreeEnvironment.commit TreeEnvironment.decision.
  Section Host.
    Context (floor:RouteScene.floor) (R:Contact.piece->Contact.piece->Prop).
    Context {hf:eqtype.Equality.type} (h:host hf).
    Local Notation X:=(eqtype.Equality.sort (host_state h)).
    Context (x:X) (s:store_record (eqtype.Equality.sort hf)) (d:Catalog.directory)
      (e:Claims.env) (xs:list N) (n:N) (ys:list N).
    Local Notation permits:=(TreeClient.permits s d e xs h).
    Local Notation decision:=(TreeEnvironment.decision s d e xs).
    Local Notation commit:=(TreeEnvironment.commit s d e xs).
    Local Notation space:=(TreeProfile.space xs n ys).
    Local Notation wire:=(PanelBoot.boot floor R xs n ys).
    Local Notation physical:=(Panel.physical floor R).
    Local Notation ended:=TreeHandoff.ended.
    Definition runs y l q b is es vs u:=
      forall (imports:bool) (Y:Type) (pack:X->Snapshot.store->Y)
        (unpack:Y->Snapshot.store) (replace:Y->Snapshot.store->Y) (io:Peripheral.port Y),
        Deploy.fits imports s xs b is vs ->
        Session.available h pack unpack replace io s xs b is vs u imports ->
        PanelClient.contract floor R h pack unpack replace io s xs b is es vs u x imports y l q.
    Definition reply a c:=match decision a c with
      | Some (Install.Success b _ _ _ _)=>Admit (TreeGuardEnd.starts b)
      | _=>Deny end.
    Definition close y l m a c k:=Panel.control floor R m (reply a c) k /\
      physical y (Panel.plus l k) (pause m (reply a c)).
    Definition accepted y l m a c b is es vs:=
      runs y l (approved m b) b is es vs (commit a c).
    Definition application y l m a c:=
      (forall v,decision a c=Some v <-> space /\ permits v) /\
      (exists k,close y l m a c k) /\
      forall k,close y l m a c k ->
        match decision a c with
        | None=>c=10 /\ ~space /\ commit a c=s /\ published (refused m) false
        | Some (Install.Failed r)=>c=0 /\ permits (Install.Failed r) /\
            commit a c=s /\ published (refused m) false
        | Some (Install.Success b is es vs z)=>c=0 /\ permits (Install.Success b is es vs z) /\
            commit a c=Instantiate.after s (Binary.ast b) vs /\
            accepted y (Panel.plus l k) m a c b is es vs
        end.
    Definition profile:=exists k,forall y es,TreeHandoff.bounded es ->
      (exists ps u a c l,wire y es ps u a c l) /\
      (forall ps u a c l,wire y es ps u a c l ->
        physical y l (ended y ps u) /\
        match c with
        | None=>exists r,TreeGuardPhase.linked u Handoff.Boot r
        | Some j=>application y l (ended y ps u) a j
        end) /\
      (served k es ->
        (forall ps u a c l,wire y es ps u a c l -> c<>None) /\
        (forall v,(exists ps u a c l,wire y es ps u a (Some c) l /\ decision a c=Some v) <->
          space /\ permits v)).
    Hypothesis B:RouteScene.read floor.
    Hypothesis H:Connectivity.interpretation R.
    Hypothesis I:TreeProfile.input xs n ys.
    Hypothesis C:CatalogBytes.decode n ys=Some e.
    Hypothesis K:Claims.synced s d e.
    Lemma control y l m a c:physical y l m -> held m (reply a c) ->
      exists k,close y l m a c k.
    Proof.
      intros A D.
      pose proof (proj2 (Panel.boundary _ _ B H m (reply a c) (Panel.single (sample m)))
        (conj D eq_refl)) as G.
      exists (Panel.single (sample m)). split;[exact G|].
      destruct G as [w [_ [_ [_ V]]]]. exact (Panel.join _ _ B H _ _ _ _ _ A V).
    Qed.
    Lemma admit y l m a c b is es vs z:
      permits (Install.Success b is es vs z) ->
      commit a c=Instantiate.after s (Binary.ast b) vs ->
      TreeGuardPhase.clean (board (approved m b)) (TreeGuardEnd.begin_at b) ->
      physical y l (approved m b) ->
      accepted y l m a c b is es vs.
    Proof.
      intros V U Q P. unfold accepted. rewrite U.
      intros imports Y pack unpack replace io F A.
      pose proof (TreeClient.success s d e xs h x _ _ _ _ _ V) as G.
      destruct V as [us [_ [_ ->]]]. unfold Instantiate.built in G.
      destruct (Deploy.prepare h x imports _ _ _ _ _ _ _ _ _ _ _ _ G F)
        as [_ [W [_ [_ [_ [_ [_ [_ D]]]]]]]].
      exact (PanelClient.correct floor R h pack unpack replace io s xs b is es vs _ x
        B H imports _ _ _ P W F D A Q).
    Qed.
    Lemma delivery y l m a c:physical y l m ->
      TreeEnvironment.application h x s d e xs n ys m a c ->
      (forall v,decision a c=Some v <-> space /\ permits v) ->
      application y l m a c.
    Proof.
      intros P A V.
      unfold application. split;[exact V|]. split.
      - apply (control _ _ _ _ _ P). unfold reply,TreeEnvironment.application in *.
        destruct (decision a c) as [[r|b is ex vs z]|].
        + exact (proj1 (proj2 (proj2 (proj2 A)))).
        + exact (proj1 (proj1 (proj2 (proj2 (proj2 A))))).
        + exact (proj1 (proj2 (proj2 (proj2 A)))).
      - intros k [_ T]. unfold reply in T. unfold TreeEnvironment.application in A.
        destruct (decision a c) as [[r|b is ex vs z]|].
        + destruct A as [E [F [G [_ [_ J]]]]]. exact (conj E (conj F (conj G J))).
        + destruct A as [E [F [G [[_ Q] _]]]].
          exact (conj E (conj F (conj G (admit _ _ _ _ _ _ _ _ _ _ F G Q T)))).
        + destruct A as [E [F [G [_ [_ J]]]]]. exact (conj E (conj F (conj G J))).
    Qed.
    Local Notation at_pins:=(PanelBoot.exact floor R xs n ys B H).
    Theorem correct:profile.
    Proof.
      destruct (TreeEnvironment.correct h x s d e xs n ys I C K) as [k T]. exists k.
      intros y es L. destruct (T y es L) as [[ps [u [a [c W]]]] [N [_ Q]]].
      split;[exists ps,u,a,c;exact (proj2 (at_pins _ _ _ _ _ _) W)|]. split.
      - intros qs w m j l F. pose proof (PanelBoot.contiguous _ _ _ _ _ B H _ _ _ _ _ _ _ F) as P.
        pose proof (proj1 (at_pins _ _ _ _ _ _) (ex_intro _ l F)) as G.
        split;[exact P|]. destruct j as [j|];[|exact (N _ _ _ G)].
        destruct (TreeEnvironment.observed h x s d e xs n ys I C K _ _ _ _ _ _ L G)
          as [A V]. exact (delivery _ _ _ _ _ P A V).
      - intro D. destruct (Q D) as [J E]. split.
        + intros qs w m j l F. exact (J _ _ _ _ (proj1 (at_pins _ _ _ _ _ _) (ex_intro _ l F))).
        + intro v. rewrite <-(E v). split.
          * intros [qs [w [m [j [l [F Z]]]]]]. exists qs,w,m,j.
            exact (conj (proj1 (at_pins _ _ _ _ _ _) (ex_intro _ l F)) Z).
          * intros [qs [w [m [j [F Z]]]]]. destruct (proj2 (at_pins _ _ _ _ _ _) F) as [l P].
            exists qs,w,m,j,l. exact (conj P Z).
    Qed.
  End Host.
End PanelEnvironment.
