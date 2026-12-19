(* SPDX-License-Identifier: Apache-2.0 *)
(* A client need not recreate the catalog with empty memories. Recover
   the addresses of the supplied objects and commit segment updates to
   the original WasmCert store. The caller supplies its actual aliases. *)
From Sable Require Export TreeResult.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module TreeClient.
  Local Open Scope N_scope.
  Local Opaque Request.prepare Binary.decode Catalog.link Claims.link
    Compact.predict TreeStage.types_of Instantiate.built Journal.rows.
  Section Client.
    Context {hf:eqtype.Equality.type} (s:store_record (eqtype.Equality.sort hf))
      (d:Catalog.directory) (e:Claims.env) (xs:list N).
    Definition grant start rows:option (@Install.status hf):=
      match Binary.decode xs with
      | Some b=>let m:=Binary.ast b in
        match TreeStage.types_of m with
        | Some (is,es)=>match Claims.link e m is,Catalog.link s d m is with
          | Some us,Some vs=>let rs:=Journal.rows b us in
            if (start=?Journal.start b) && (Declarations.len rs<=?Receipt.events) &&
                Receipt.same rows (Journal.stream rs)
            then Some (Install.Success b is es vs (Instantiate.built s m vs))
            else None
          | _,_=>None end
        | _=>None end
      | _=>None end.
    Definition read (ws:list N):option (@Install.status hf):=match ws with
      | 0::start::rows=>grant start rows
      | [1]=>Some (Install.Failed Install.BadBytes)
      | [2]=>Some (Install.Failed Install.Invalid)
      | [3]=>Some (Install.Failed Install.Unlinked)
      | [4]=>Some (Install.Failed Install.Segment)
      | [5]=>Some (Install.Failed Install.Exhausted)
      | _=>None end.
    Context (h:host hf) (x:eqtype.Equality.sort (host_state h)).
    Local Notation correct:=(TreeBoot.correct h s d e xs).
    Definition installed b is es us vs:=
      Forall2 (Claims.refers s d e) vs us /\
      Claims.link e (Binary.ast b) is=Some us /\
      Install.accepted h s d Receipt.cap xs b is es vs (Instantiate.built s (Binary.ast b) vs).
    Definition permits v:=match v with
      | Install.Failed r=>Install.rejected h s d Receipt.cap xs r \/
          (r=Install.Exhausted /\ exists b is es us,correct (Compact.Prepared b is es us) /\
            TreeBoot.extra b us)
      | Install.Success b is es vs z=>exists us,installed b is es us vs /\
          TreeStage.fits b us /\ z=Instantiate.built s (Binary.ast b) vs
      end.
    Lemma ok b is es us vs:installed b is es us vs -> TreeStage.fits b us ->
      read (TreeBoot.answer (Compact.Prepared b is es us))=
        Some (Install.Success b is es vs (Instantiate.built s (Binary.ast b) vs)).
    Proof.
      intros [_ [K [[B [_ T]] [L _]]]] E.
      apply Binary.exact in B. apply Catalog.accepts in L.
      unfold TreeStage.fits in E. apply N.leb_le in E.
      cbn [TreeBoot.answer]. rewrite E. cbn [read]. unfold grant.
      now rewrite B,(TreeStage.types_ok _ _ _ T),K,L,N.eqb_refl,E,
        (proj2 (Receipt.equal _ _) eq_refl).
    Qed.
    Lemma bad r:read (TreeBoot.answer (Compact.Rejected r))=Some (Install.Failed r).
    Proof. destruct r;reflexivity. Qed.
    Lemma full b is es us:TreeBoot.extra b us ->
      read (TreeBoot.answer (Compact.Prepared b is es us))=Some (Install.Failed Install.Exhausted).
    Proof. unfold TreeBoot.extra. intro D. cbn [TreeBoot.answer]. now rewrite (proj2 (N.leb_gt _ _) D). Qed.
    Theorem sound p:correct p -> exists v,read (TreeBoot.answer p)=Some v /\ permits v.
    Proof.
      intro H. destruct p as [r|b is es us].
      - exists (Install.Failed r). split;[apply bad|now left].
      - destruct (N.leb_spec (Declarations.len (Journal.rows b us)) Receipt.events) as [E|E].
        + destruct H as [vs I]. eexists. split;[exact (ok _ _ _ _ _ I E)|].
          cbn [permits]. exists us. split;[exact I|now split].
        + exists (Install.Failed Install.Exhausted). split;[exact (full _ _ _ _ E)|].
          right. split;[reflexivity|]. exists b,is,es,us. now split.
    Qed.
    Context (n:N) (ys:list N).
    Hypothesis C:CatalogBytes.decode n ys=Some e.
    Hypothesis K:Claims.synced s d e.
    Local Notation raw:=(Request.prepare (xs,n,ys)).
    Lemma exact p:correct p -> raw=TreeBoot.answer p.
    Proof.
      intro H. rewrite TreeBoot.value,C,(proj2 (TreeBoot.interpretation h x s d e xs K p) H).
      reflexivity.
    Qed.
    Theorem defined:exists v,read raw=Some v /\ permits v.
    Proof.
      rewrite TreeBoot.value,C. apply sound.
      exact (proj1 (TreeBoot.interpretation h x _ _ _ _ K _) eq_refl).
    Qed.
    Theorem complete v:read raw=Some v <-> permits v.
    Proof.
      split.
      - intros E. destruct defined as [w [L H]]. now rewrite E in L;injection L as ->.
      - destruct v as [r|b is es vs z].
        + intros [H|[-> [b [is [es [us [I D]]]]]]].
          * rewrite (exact (Compact.Rejected r) H). apply bad.
          * rewrite (exact _ I). exact (full _ _ _ _ D).
        + intros [us [I [D ->]]].
          rewrite (exact (Compact.Prepared b is es us) (ex_intro _ vs I)).
          exact (ok _ _ _ _ _ I D).
    Qed.
    Theorem success b is es vs z:permits (Install.Success b is es vs z) ->
      Install.run s d Receipt.cap xs=Install.Success b is es vs z.
    Proof. intros [us [[_ [_ H]] [_ ->]]]. apply (Install.exact h x). exact H. Qed.
  End Client.
End TreeClient.
