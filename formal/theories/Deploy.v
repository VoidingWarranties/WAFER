(* SPDX-License-Identifier: Apache-2.0 *)
(* Bridge the total reference installer to the processor's static and
   dynamic preconditions. Capacity and host representability are separate
   from WebAssembly validity and instantiation. *)
From Sable Require Export Descriptors.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module Deploy.
  Local Open Scope N_scope.
  Module C:=Catalog.
  Module D:=Declarations.
  Module B0:=Binary.
  Module F:=Descriptors.
  Module A:=Allocation.
  Module T:=ModuleTypes.
  Module S0:=StoreShape.
  Module M:=Materialize.
  Module R:=Rows.
  Definition declared_type m f :=
    nth (let '(Mk_typeidx k):=modfunc_type f in k) (mod_types m) (Tf [] []).
  Definition types m:=map (declared_type m) (mod_funcs m).
  Definition context m is:=T.env m is (types m).
  Lemma computed m c xs ts :
    tc_types_t c=mod_types m ->
    Forall2 (module_func_typing c) xs ts -> map (declared_type m) xs=ts.
  Proof.
    intros L H. induction H as [|[[j] ls es] t xs ts H Q IH];[reflexivity|].
    cbn [map declared_type modfunc_type]. rewrite IH. f_equal.
    pose proof (F.body_type _ _ _ H) as K. rewrite L in K. exact K.
  Qed.
  Lemma specification m is es :
    module_typing m is es ->
    T.declared m is (types m) /\ incl (tc_func_t (context m is)) (mod_types m) /\
    pred_option (module_start_typing (context m is)) (mod_start m)=true /\
    Forall2 (fun x t=>module_export_typing (context m is) (modexp_desc x) t=true)
      (mod_exports m) es.
  Proof.
    intro H. destruct (Initializer.contexts m is es H) as [ts [U [_ [_ [_ [S [I X]]]]]]].
    assert (V:types m=ts) by exact (computed m (T.env m is ts) _ _ eq_refl U).
    unfold context. rewrite V. split;[exact U|].
    split;[|now split]. apply incl_app.
    - exact (F.imported _ _ _ I).
    - exact (F.member _ _ _ U).
  Qed.
  Definition native is idx := (length (ext_t_funcs is)<=idx)%nat.
  Definition entry m is idx args r :=
    native is idx /\
    nth_error (tc_func_t (context m is)) idx=Some (Tf (map typeof args) (sigs r)).
  Section Store.
    Context {hf:eqtype.Equality.type}.
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Definition installed (s:store) rom b is vs (u:store) idx args :=
      F.load u (A.fresh s (B0.ast b) vs) (N.of_nat idx) args rom b is (types (B0.ast b)).
    Record fits imports (s:store) (rom:list N) b is vs : Prop := {
      code:D.len rom<2^32;
      addresses:F.capacity b is (types (B0.ast b)) (A.fresh s (B0.ast b) vs);
      objects_ok:S0.external s (B0.ast b) vs;
      writable:M.private (A.fresh s (B0.ast b) vs) (context (B0.ast b) is);
      foreign:F.services imports s vs
    }.
    Definition complete (s:store) (u:store) m vs :=
      s_funcs u=s_funcs s++map (A.native (A.fresh s m vs)) (mod_funcs m).
    Lemma invoke_native (s u:store) m vs is idx addr ps rs :
      length (C.functions vs)=length (ext_t_funcs is) ->
      native is idx -> T.declared m is (types m) ->
      nth_error (tc_func_t (context m is)) idx=Some (Tf ps rs) ->
      nth_error (inst_funcs (A.fresh s m vs)) idx=Some addr ->
      complete s u m vs ->
      exists ts es,nth_error (s_funcs u) addr=
        Some (FC_func_native (A.fresh s m vs) (Tf ps rs) ts es).
    Proof.
      intros E L Q H J X. unfold native in L. unfold complete in X.
      cbn [context T.env tc_func_t] in H. rewrite nth_error_app2 in H by assumption.
      cbn [A.fresh inst_funcs] in J. rewrite nth_error_app2,E in J by lia.
      destruct (F.seq_index _ _ _ _ J) as [_ ->].
      destruct (C.right _ _ _ _ _ Q H) as [f [R0 W]].
      exists (modfunc_locals f),(modfunc_body f).
      rewrite X,A.later,nth_error_map,R0. cbn [option_map].
      destruct f as [[k] ts es]. pose proof (F.body_type _ _ _ W) as V.
      change (nth k (mod_types m) (Tf [] [])=Tf ps rs) in V.
      cbn [A.native modfunc_type A.fresh inst_types]. now rewrite V.
    Qed.
    Lemma ready imports (s u:store) rom b is es vs idx args r addr :
      let m:=B0.ast b in let i:=A.fresh s m vs in
      fits imports s rom b is vs -> B0.source rom b ->
      Mvp.typing m is es -> Forall2 (external_typing hf s) vs is ->
      S0.shape u i (context m is) -> complete s u m vs ->
      entry m is idx args r -> nth_error (inst_funcs i) idx=Some addr ->
      let p:=installed s rom b is vs u idx args in
      @Initial.ready hf imports p u (image p) args addr r.
    Proof.
      intros m i [H K Y W F0] E [V [Sing _]] I Q X [N0 J] R0 p.
      destruct (specification m is es V) as [T0 [L _]].
      destruct (C.components _ _ _ I) as [A0 _].
      destruct (invoke_native s u m vs is idx addr _ _ (Forall2_length A0) N0 T0 J R0 X) as [ts [ys U]].
      pose proof (F.indices _ _ _ _ K) as Z0.
      assert (B1:N.of_nat idx<2^32).
      { pose proof (Variables.present _ _ _ R0) as Z1. unfold Variables.indexed in Z1.
        change (D.len (inst_funcs i)<=Records.null) in Z0. unfold D.len,Records.null in Z0. lia. }
      constructor.
      - apply (F.dictionary imports s u vs _ args rom b is _ E H K F0 T0 I X).
        exact (M.linked u i _ _ _ _ _ _ Q B1 (F.types _ _ _ _ K) Z0 L Sing).
      - exact (M.objects _ _ _ _ _ _ _ _ Q W).
      - apply R.input.
      - pose proof (M.header u i _ _ args (F.rows b is (types m)) (B0.maps b) Q B1) as B2.
        exists (N.of_nat idx). rewrite Nat2N.id. eexists _,_,_,ts,ys.
        split;[exact B2|]. now split.
    Qed.
    Definition target (s:store) b vs idx :=
      nth idx (inst_funcs (A.fresh s (B0.ast b) vs)) 0%nat.
    Definition deployable imports s rom b is vs u :=
      forall idx args r,entry (B0.ast b) is idx args r ->
      let addr:=target s b vs idx in let p:=installed s rom b is vs u idx args in
      nth_error (inst_funcs (inst p)) idx=Some addr /\
      @Initial.ready hf imports p u (image p) args addr r.
    Context (h:host hf) (hs:eqtype.Equality.sort (host_state h)).
    Theorem prepare imports (s:store) d cap rom b is es vs u i exps start :
      Install.run s d cap rom=Install.Success b is es vs (u,i,exps,start) ->
      fits imports s rom b is vs ->
      let m:=B0.ast b in
      B0.source rom b /\ Mvp.typing m is es /\ C.linked s d m is vs /\
      instantiate hf h s m vs (u,i,exps,start) /\
      i=A.fresh s m vs /\ u=Instantiate.after s m vs /\
      exps=map (A.export i) (mod_exports m) /\ start=Instantiate.start m i /\
      deployable imports s rom b is vs u.
    Proof.
      intros H K m. apply (Install.exact h hs) in H.
      destruct H as [[E [_ U]] [L Z0]]. pose proof (proj2 L) as I.
      split;[exact E|]. split;[exact U|]. split;[exact L|]. split;[exact Z0|].
      apply (Instantiate.exact h hs _ _ _ is es _ U I) in Z0.
      unfold Instantiate.run in Z0. destruct (Instantiate.bounds _ _ _) eqn:X; [|discriminate].
      unfold Instantiate.built in Z0. inversion Z0;subst i u exps start.
      split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
      destruct (specification m is es (proj1 U)) as [T0 _].
      pose proof (S0.installed h hs s m vs is es _ U I (objects_ok _ _ _ _ _ _ K) T0 X) as Q.
      intros idx args r J. destruct (C.right _ _ _ _ _ (S0.funcs _ _ _ Q) (proj2 J))
        as [addr [R0 _]].
      assert (V:target s b vs idx=addr) by (unfold target;now apply nth_error_nth).
      rewrite V. split;[exact R0|].
      eapply ready;[exact K|exact E|exact U|exact I|exact Q| |exact J|exact R0].
      exact (Segments.functions_stay _ _ _ (Segments.applied _ _ _ X)).
    Qed.
  End Store.
End Deploy.
