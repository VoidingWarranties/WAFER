(* SPDX-License-Identifier: Apache-2.0 *)
(* Name resolution without a lower bound on the selected index.
   A start or export may itself denote an imported host function. *)
From Sable Require Export Session.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module HostedEntry.
  Local Open Scope N_scope.
  Definition permits b es:=Session.permitted b [] es.
  Definition signature b is (a:Session.request):=
    nth_error (tc_func_t (Deploy.context (Binary.ast b) is)) (Session.index a)=
      Some (Callback.signature (Session.args a) (Session.result a)).
  Lemma start b is es a:Mvp.typing (Binary.ast b) is es ->
    mod_start (Binary.ast b)=Some (Exports.starts (Session.index a)) ->
    Session.args a=[] -> Session.result a=None -> signature b is a.
  Proof.
    intros R J V T. unfold signature. rewrite V,T.
    destruct (Deploy.specification _ _ _ (proj1 R)) as [_ [_ [K _]]]. rewrite J in K.
    cbn [pred_option module_start_typing Exports.starts modstart_func] in K.
    apply andb_true_iff in K as [_ L]. destruct (nth_error _ _) eqn:X in L;[|discriminate].
    apply Catalog.same_type in L. subst. exact X.
  Qed.
  Lemma named b is es k a:Mvp.typing (Binary.ast b) is es ->
    Exports.exposed (Binary.ast b) es k (Session.index a) (Session.args a) (Session.result a) ->
    signature b is a /\ Exports.lookup k (mod_exports (Binary.ast b))=Some (Exports.func (Session.index a)).
  Proof.
    intros [B [_ [_ [_ [_ [_ [X _]]]]]]] [n [J L]].
    split;[|exact (Exports.unique _ _ _ X (nth_error_In _ _ J))].
    destruct (Deploy.specification _ _ _ B) as [_ [_ [_ K]]].
    destruct (Catalog.left _ _ _ _ _ K J) as [t [E V]].
    rewrite L in E. inversion E;subst t.
    cbn [modexp_desc Exports.func module_export_typing] in V.
    apply andb_true_iff in V as [_ G]. destruct (nth_error _ _) eqn:Y in G;[|discriminate].
    apply Catalog.same_type in G. subst. exact Y.
  Qed.
  Theorem typed b is es first a:Mvp.typing (Binary.ast b) is es -> permits b es first a ->
    signature b is a.
  Proof.
    intros R [_ E]. destruct (Session.key a) as [k|],first.
    - exact (proj1 (named _ _ _ k a R (proj2 E))).
    - exact (proj1 (named _ _ _ k a R E)).
    - exact (start _ _ _ _ R (proj1 E) (proj1 (proj2 E)) (proj2 (proj2 E))).
    - contradiction.
  Qed.
  Section Stores.
    Context {hf:eqtype.Equality.type}.
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Record guest:=Guest {
      prior:store; text:list N; file:Binary.file;
      needed:list extern_t; exports:list extern_t; slots:list v_ext
    }.
    Definition ast g:=Binary.ast (file g).
    Definition types g:=Deploy.context (ast g) (needed g).
    Definition instance g:=Allocation.fresh (prior g) (ast g) (slots g).
    Definition final g:=Instantiate.after (prior g) (ast g) (slots g).
    Definition cpu g:=Session.machine (prior g) (text g) (file g) (needed g) (slots g) (final g).
    Definition addr g a:=Deploy.target (prior g) (file g) (slots g) (Session.index a).
    Definition accept g:=permits (file g) (exports g).
    Definition valid g:=signature (file g) (needed g).
    Definition selected g:=Session.selected (prior g) (file g) (slots g).
    Record ready g:Prop:=Ready {
      fits:Deploy.fits true (prior g) (text g) (file g) (needed g) (slots g);
      source:Binary.source (text g) (file g);
      checked:Mvp.typing (ast g) (needed g) (exports g);
      bound:Forall2 (external_typing hf (prior g)) (slots g) (needed g);
      shape:StoreShape.shape (final g) (instance g) (types g);
      functions:Deploy.complete (prior g) (final g) (ast g) (slots g)
    }.
    Theorem installed (h:host hf) (x:eqtype.Equality.sort (host_state h)) s d cap xs b is es vs z:
      Install.run s d cap xs=Install.Success b is es vs z ->
      Deploy.fits true s xs b is vs -> ready (Guest s xs b is es vs).
    Proof.
      destruct z as [[[u i] exps] entry]. intros H F.
      destruct (Deploy.prepare h x true s d cap xs b is es vs u i exps entry H F)
        as [B [T [[_ L] [I [_ [U _]]]]]].
      apply (Instantiate.exact h x _ _ _ is es _ T L) in I.
      unfold Instantiate.run in I. destruct (Instantiate.bounds _ _ _) eqn:K;[|discriminate].
      destruct (Deploy.specification _ _ _ (proj1 T)) as [W _].
      constructor;[exact F|exact B|exact T|exact L| |].
      - exact (StoreShape.installed h x _ _ _ _ _ _ T L (Deploy.objects_ok _ _ _ _ _ _ F) W K).
      - exact (Segments.functions_stay _ _ _ (Segments.applied _ _ _ K)).
    Qed.
    Lemma address g a:ready g -> valid g a ->
      nth_error (inst_funcs (instance g)) (Session.index a)=Some (addr g a).
    Proof.
      intros R K. destruct (Catalog.right _ _ _ _ _ (StoreShape.funcs _ _ _ (shape _ R)) K)
        as [j [J _]]. transitivity (Some j);[exact J|].
      f_equal. symmetry. exact (@nth_error_nth _ _ _ _ 0%nat J).
    Qed.
    Lemma small g a:ready g -> valid g a -> N.of_nat (Session.index a)<2^32.
    Proof.
      intros R T. pose proof (Variables.present _ _ _ (address _ _ R T)) as J.
      pose proof (Descriptors.indices _ _ _ _ (Deploy.addresses _ _ _ _ _ _ (fits _ R))) as I.
      change (Declarations.len (inst_funcs (instance g))<=Records.null) in I.
      unfold Variables.indexed in J. unfold Declarations.len,Records.null in I. lia.
    Qed.
    Theorem resolved g first a:ready g -> accept g first a -> valid g a /\ selected g a.
    Proof.
      intros R E. pose proof (checked _ R) as H. pose proof (typed _ _ _ _ _ H E) as T.
      split;[exact T|]. pose proof (address g a R T) as J.
      destruct E as [_ E]. unfold selected,Session.selected.
      destruct (Session.key a) as [k|],first.
      - rewrite Exports.publish,(proj2 (named _ _ _ k a H (proj2 E))). reflexivity.
      - rewrite Exports.publish,(proj2 (named _ _ _ k a H E)). reflexivity.
      - destruct E as [K V]. split;[|exact V]. unfold Instantiate.start. rewrite K. exact J.
      - contradiction.
    Qed.
  End Stores.
End HostedEntry.
