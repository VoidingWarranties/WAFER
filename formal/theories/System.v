(* SPDX-License-Identifier: Apache-2.0 *)
(* One conditional theorem from candidate and catalog bytes at boot,
   through publication, to a series of physical calls and their reductions. *)
From Sable Require Export Session.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module System.
  Local Open Scope N_scope.
  Local Opaque BootSource.rom BootLaunch.machine BootLaunch.loaded BootSource.store
    PowerModel.circuit Sequential.stream Sequential.tick.
  Section Candidate.
    Context {hf:eqtype.Equality.type} (h:host hf).
    Local Notation X:=(eqtype.Equality.sort (host_state h)).
    Context (x:X) (s:store_record (eqtype.Equality.sort hf)) (d:Catalog.directory)
      (e:Claims.env) (xs:list N) (n:N) (ys:list N).
    Hypothesis wire:CatalogBytes.decode n ys=Some e.
    Hypothesis sync:Claims.synced s d e.
    Definition continuation b is es vs u:=
      forall (imports:bool) (M:Type) (pack:X->Snapshot.store->M) (unpack:M->Snapshot.store)
        (replace:M->Snapshot.store->M) (device:Peripheral.port M),
      Deploy.fits imports s xs b is vs ->
      Session.available h pack unpack replace device s xs b is vs u imports ->
      forall calls,
        Session.runs h pack unpack replace device s xs b is es vs u x true None calls ->
        Session.meaning h pack unpack replace device s xs b is vs u imports x None x u calls /\
        Handoff.run Handoff.Idle (Session.schedule b calls)=
          (if Session.released b calls then Handoff.Ready else Handoff.Aborted) /\
        Handoff.count Handoff.starts Handoff.Idle (Session.schedule b calls)=
          match Binary.start b with Some _=>1%nat|None=>O end.
    Definition answer loader z:=
      let u:=Publication.commit s d xs n ys z in
      match Publication.verdict xs n ys z with
      | None=>u=s
      | Some (Compact.Rejected r)=>u=s /\ Install.rejected h s d Receipt.cap xs r /\
          Publication.completed loader xs n ys z [AI_trap]
      | Some (Compact.Prepared b is es us)=>exists vs,
          Publication.issued h s d e xs n ys b z is es us vs /\
          (exists i,Publication.completed loader xs n ys z (Flow.stack [VAL_int32 i]) /\
            Linear.raw (VAL_int32 i)=Declarations.len (Journal.rows b us)) /\
          continuation b is es vs u
      end.
    Theorem interpret loader z :
      BootLaunch.launched loader xs n ys -> GateBoot.run loader xs n ys z -> answer loader z.
    Proof.
      intros L R. unfold answer.
      destruct (Publication.verdict xs n ys z) as [[r|b is es us]|] eqn:V.
      - destruct (GateBoot.denied h x s d e xs n ys wire sync loader z L R r V)
          as [_ [C [G [_ U]]]]. exact (conj U (conj G C)).
      - destruct (GateBoot.grant h x s d e xs n ys wire sync loader z L R
          ltac:(rewrite V;reflexivity)) as [_ [b' [is' [es' [us' [vs [W [I [K _]]]]]]]]].
        rewrite V in W. inversion W;subst. exists vs. split;[exact I|]. split;[exact K|].
        destruct I as [_ [E [_ U]]]. rewrite U.
        intros imports M pack unpack replace device Fits Service calls Trace.
        unfold Instantiate.built in E.
        destruct (Deploy.prepare h x imports _ _ _ _ _ _ _ _ _ _ _ _ E Fits)
          as [_ [T [_ [_ [_ [_ [_ [_ Y]]]]]]]].
        split.
        + exact (Session.series h _ _ _ _ _ _ _ _ _ _ _ _ T Fits Y Service _ _ Trace).
        + exact (Session.publication h _ _ _ _ _ _ _ _ _ _ _ _ _ Trace).
      - apply Publication.rollback. rewrite V. discriminate.
    Qed.
    Theorem candidate : BootMemory.blob xs -> n<2^32 -> BootMemory.blob ys ->
      SiliconExecution.physical /\
      exists loader types,BootSource.checked loader types /\ BootLaunch.launched loader xs n ys /\
        forall z,GateBoot.run loader xs n ys z -> GateBoot.saved loader xs n ys z /\ answer loader z.
    Proof.
      intros X0 N Y. destruct (GateBoot.boot xs n ys X0 N Y) as [P [loader [types [T [L C]]]]].
      split;[exact P|]. exists loader,types. split;[exact T|]. split;[exact L|].
      intros z R. split;[exact (proj1 (C _ R))|exact (interpret _ _ L R)].
    Qed.
  End Candidate.
End System.
