(* SPDX-License-Identifier: Apache-2.0 *)
(* Boot witnesses include a completed run of both circuits, the
   WasmCert reduction of the loader, and the publication decision. *)
From WAFER Require Export Bench.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Import Bench.
Module BenchBoot.
  Local Open Scope N_scope.
  Local Opaque BootSource.rom BootSeed.file BootLaunch.machine BootLaunch.loaded
    BootSeed.test GuardRun.latch GuardRun.output PowerModel.circuit Publication.verdict.
  Section Stage.
    Context {hf:eqtype.Equality.type} (h:host hf) (x:eqtype.Equality.sort (host_state h))
      (s:store_record (eqtype.Equality.sort hf)) (d:Catalog.directory) (e:Claims.env)
      (xs:list N) (n:N) (ys:list N).
    Local Notation boot:=BootSeed.file.
    Local Notation decision:=(Publication.verdict xs n ys).
    Local Notation commit:=(Publication.commit s d xs n ys).
    Definition inputs:=CatalogBytes.decode n ys=Some e /\ Claims.synced s d e /\
      BootMemory.blob xs /\ n<2^32 /\ BootMemory.blob ys.
    Definition complete k p (a:state) ds z u:=
      GuardEnd.physical /\ BootReplay.finished xs n ys k z /\ loaded a ds xs n ys z u /\
      GateBoot.saved boot xs n ys z /\ Publication.observed boot xs n ys z /\ decision z=Some p.
    Definition denied k r a ds:=
      exists z u,complete k (Compact.Rejected r) a ds z u /\
        Publication.completed boot xs n ys z [AI_trap] /\
        Install.rejected h s d Receipt.cap xs r /\ commit z=s /\
        held u Deny /\ GuardPhase.clean (board (refused u)) Handoff.Aborted /\
        published (refused u) false.
    Definition issued k b is es us a ds z u vs:=
      complete k (Compact.Prepared b is es us) a ds z u /\
      (exists i,Publication.completed boot xs n ys z (Flow.stack [VAL_int32 i]) /\
        Linear.raw (VAL_int32 i)=Declarations.len (Journal.rows b us)) /\
      Publication.issued h s d e xs n ys b z is es us vs /\
      held u (Admit (GuardEnd.starts b)) /\
      GuardPhase.clean (board (approved u b)) (GuardEnd.begin_at b).
    Hypothesis valid:inputs.
    Lemma applied k p z:BootReplay.finished xs n ys k z -> decision z=Some p ->
      forall a ds,served (N.to_nat k) ds -> exists u,complete k p a ds z u.
    Proof.
      intros R T a ds S0. destruct valid as [_ [_ [X [N Y]]]].
      destruct (loader _ _ _ _ _ R a ds S0) as [u L].
      destruct (semantics _ _ _ _ _ _ _ _ X Y (checked _ _ _ X N Y) (proj1 S0) L T) as [F V].
      exists u. exact (conj GuardEnd.exact (conj R (conj L (conj F (conj V T))))).
    Qed.
    Theorem reject k r:BootReplay.delivered xs n ys k (1+Receipt.code r) ->
      forall a ds,served (N.to_nat k) ds -> denied k r a ds.
    Proof.
      intros D a ds S0. destruct valid as [C [Q _]].
      destruct (BootReplay.rejected _ _ _ _ r D) as [z [R T]].
      destruct (applied k _ _ R T a ds S0) as [u L]. exists z,u. split;[exact L|].
      destruct L as [_ [_ [H [_ [V _]]]]].
      destruct (Publication.rejected h x _ _ _ _ _ _ C Q _ _ r V T) as [A [B [_ M]]].
      exact (conj A (conj B (conj M (denial _ _ _ _ _ _ _ H)))).
    Qed.
    Theorem grant k b is es us:BootReplay.delivered xs n ys k 1 ->
      Compact.predict e Receipt.cap xs=Compact.Prepared b is es us ->
      forall a ds,served (N.to_nat k) ds -> exists z u vs,issued k b is es us a ds z u vs.
    Proof.
      intros D K a ds S0. destruct valid as [C [Q _]].
      destruct (BootReplay.prepared _ _ _ _ D) as [z [R [f [rs [ts [js P]]]]]].
      pose proof (proj1 (proj1 (Publication.exact _ _ _ _ _ _ C) P)) as E0.
      rewrite K in E0. injection E0 as <- <- <- <-.
      destruct (applied k _ _ R P a ds S0) as [u L].
      destruct L as [G [I [H [S1 [V U]]]]].
      destruct (Publication.prepared h x _ _ _ _ _ _ C Q _ _ _ _ _ _ V P)
        as [A [_ [_ [vs W]]]].
      exists z,u,vs. split;[exact (conj G (conj I (conj H (conj S1 (conj V U)))))|].
      split;[exact A|]. split;[exact W|].
      exact (GuardEnd.accept _ _ _ _ _ _ _ _ _ _ _ C P (proj2 (proj2 H)) (allowed u b)).
    Qed.
  End Stage.
  Local Notation h:=ClosedSource.E.host_instance.
  Local Notation s:=empty_store_record.
  Definition local xs k b es a ds z u:=issued h s [] [] xs 0 [] k b [] es [] a ds z u [].
  Lemma empty xs:BootMemory.blob xs -> inputs s [] [] xs 0 [].
  Proof.
    intro X. split;[reflexivity|]. split;[constructor|].
    split;[exact X|]. split;[reflexivity|exact (proj1 (BootReplay.small []) eq_refl)].
  Qed.
  Theorem accepted xs k b es:
    BootMemory.blob xs -> BootReplay.delivered xs 0 [] k 1 ->
    Compact.predict [] Receipt.cap xs=Compact.Prepared b [] es [] ->
    forall a ds,served (N.to_nat k) ds -> exists z u,local xs k b es a ds z u.
  Proof.
    intros X D P a ds V.
    destruct (grant h tt _ _ _ _ _ _ (empty _ X) _ _ _ _ _ D P a ds V) as [z [u [vs U]]].
    pose proof (proj1 (proj1 (proj2 (proj2 U)))) as R.
    inversion R;subst vs. now exists z,u.
  Qed.
  Definition rejection xs k r:=forall a ds,served (N.to_nat k) ds ->
    denied h s [] xs 0 [] k r a ds.
  Lemma rejected xs k r:BootReplay.bounded xs=true ->
    BootReplay.delivered xs 0 [] k (1+Receipt.code r) -> rejection xs k r.
  Proof.
    intro X. exact (reject h tt _ _ _ _ _ _ (empty xs (proj1 (BootReplay.small _) X)) k r).
  Qed.
End BenchBoot.
