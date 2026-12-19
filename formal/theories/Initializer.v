(* SPDX-License-Identifier: Apache-2.0 *)
(* Constant expressions read only the immutable part of the imported
   prefix. Computing them before allocation has exactly the reduction
   required by instantiate after allocation, for every host state. *)
From Sable Require Export Allocation Flow.
From Wasm Require instantiation_properties typing_inversion.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
Module Initializer.
  Definition zero := Wasm_int.int_of_Z i32m 0.
  Definition eval (gs:list global) (as0:list nat) es :=
    match es with
    | [BI_const v]=>v
    | [BI_get_global k]=>
        match nth_error as0 k with
        | Some j=>match nth_error gs j with Some g=>g_val g|_=>VAL_int32 zero end
        | _=>VAL_int32 zero end
    | _=>VAL_int32 zero end.
  Definition as_i32 v := match v with VAL_int32 n=>n|_=>zero end.
  Definition inits gs vs m :=
    map (fun g=>eval gs (Catalog.globals vs) (modglob_init g)) (mod_globals m).
  Definition elements gs vs m :=
    map (fun x=>as_i32 (eval gs (Catalog.globals vs) (modelem_offset x))) (mod_elem m).
  Definition data gs vs m :=
    map (fun x=>as_i32 (eval gs (Catalog.globals vs) (moddata_offset x))) (mod_data m).
  Section Reduce.
    Context {hf:eqtype.Equality.type}.
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Context (h:host hf) (hs:eqtype.Equality.sort (host_state h)).
    Definition computes (st:store) inst es v :=
      @reduce_trans hf h (hs,st,Build_frame [] inst,to_e_list es)
        (hs,st,Build_frame [] inst,[AI_basic (BI_const v)]).
    Lemma correct (st:store) m vs is gvs c suffix es t :
      tc_global c=ext_t_globs is++suffix ->
      Forall2 (external_typing hf st) vs is ->
      const_exprs c es=true ->
      const_exprs (ModuleTypes.restricted is) es=true ->
      be_typing c es (Tf [] [t]) ->
      let i:=Allocation.fresh st m vs in let s:=Allocation.extend st m i gvs in
      let v:=eval (s_globals st) (Catalog.globals vs) es in
      typeof v=t /\ computes s i es v.
    Proof.
      intros L I C G T i s.
      destruct (instantiation_properties.const_exprs_impl _ _ _ C T) as [x [-> _]].
      cbn [const_exprs seq.all] in G. apply andb_true_iff in G as [G _].
      destruct x;try discriminate.
      - match goal with
        | H: be_typing _ [BI_get_global ?k] _ |- _ => rename k into k0 end.
        cbn [const_expr ModuleTypes.restricted tc_global] in G. apply andb_true_iff in G as [_ G].
        destruct (nth_error (ext_t_globs is) k0) as [ty|] eqn:J;[|discriminate].
        destruct (@typing_inversion.Get_global_typing _ _ _ _ T) as [ty' [K [E _]]].
        rewrite L,(Allocation.earlier suffix _ _ _ J) in K.
        destruct (Catalog.components _ _ _ I) as [_ [_ [_ A]]].
        destruct (Catalog.right _ _ _ _ _ A J) as [j [R [g [H [V M]]]]].
        cbn [eval]. rewrite R,H. split.
        + cbn [option_map] in K. cbn [seq.cat] in E. congruence.
        + apply Flow.sound,Flow.single. apply r_get_global.
          unfold sglob_val,sglob,sglob_ind. cbn [f_inst i Allocation.fresh inst_globs].
          rewrite (Allocation.earlier _ _ _ _ R). cbn [option_bind s Allocation.extend s_globals].
          rewrite (Allocation.earlier _ _ _ _ H). reflexivity.
      - apply typing_inversion.BI_const_typing in T. cbn [seq.cat] in T.
        split;[cbn [eval];congruence|apply Relation_Operators.rt_refl].
    Qed.
    Lemma offset (st:store) m vs is gvs c suffix es :
      tc_global c=ext_t_globs is++suffix ->
      Forall2 (external_typing hf st) vs is ->
      const_exprs c es=true ->
      const_exprs (ModuleTypes.restricted is) es=true ->
      be_typing c es (Tf [] [T_i32]) ->
      let i:=Allocation.fresh st m vs in let s:=Allocation.extend st m i gvs in
      let v:=eval (s_globals st) (Catalog.globals vs) es in
      computes s i es (VAL_int32 (as_i32 v)).
    Proof.
      intros L I C G T.
      destruct (correct st m vs is gvs c suffix es T_i32 L I C G T) as [A B].
      destruct (eval _ _ _);try discriminate;exact B.
    Qed.
    Lemma globals (st:store) m vs is gvs :
      Forall2 (external_typing hf st) vs is ->
      Forall2 (module_glob_typing (ModuleTypes.restricted is))
        (mod_globals m) (gather_m_g_types (mod_globals m)) ->
      let i:=Allocation.fresh st m vs in let s:=Allocation.extend st m i gvs in
      let vs0:=inits (s_globals st) vs m in
      Forall2 (fun g v=>typeof v=tg_t (modglob_type g)) (mod_globals m) vs0 /\
      instantiation_spec.instantiate_globals hf h i hs s m vs0.
    Proof.
      intros I G i s vs0. unfold vs0,inits,instantiation_spec.instantiate_globals.
      remember (gather_m_g_types (mod_globals m)) as ys eqn:Q in G. clear Q.
      induction G as [|[ty es] y gs ys [C [L T]] G [A B]]; [split;constructor|].
      subst y. destruct (correct st m vs is gvs (ModuleTypes.restricted is) [] es _ (eq_sym (app_nil_r _)) I C C T)
        as [X Y]. split;constructor;assumption.
    Qed.
  End Reduce.
  Lemma contexts m is es : module_typing m is es ->
    exists fts, let c:=ModuleTypes.env m is fts in
    ModuleTypes.declared m is fts /\
    Forall2 (module_glob_typing (ModuleTypes.restricted is))
      (mod_globals m) (gather_m_g_types (mod_globals m)) /\
    Forall (module_elem_typing c) (mod_elem m) /\
    Forall (module_data_typing c) (mod_data m) /\
    pred_option (module_start_typing c) (mod_start m)=true /\
    Forall2 (fun x t=>module_import_typing c (imp_desc x) t=true) (mod_imports m) is /\
    Forall2 (fun x t=>module_export_typing c (modexp_desc x) t=true) (mod_exports m) es.
  Proof.
    destruct m. intros (fts&gts&F&T&M&G&E&D&S&I&X).
    destruct (ModuleTypes.globs _ _ _ G) as [L _]. subst gts.
    exists fts. repeat split;assumption.
  Qed.
  Lemma mapped {A B} (f:A->B) (P:A->B->Prop) xs :
    (forall x, In x xs -> P x (f x)) -> Forall2 P xs (map f xs).
  Proof.
    induction xs as [|x xs IH];intro T;[constructor|].
    constructor;[apply T;now left|apply IH;intros;apply T;now right].
  Qed.
  Section Prepare.
    Context {hf:eqtype.Equality.type} (h:host hf) (hs:eqtype.Equality.sort (host_state h)).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Theorem initialized (st:store) m vs is es :
      Mvp.typing m is es -> Forall2 (external_typing hf st) vs is ->
      let gs:=s_globals st in let vs0:=inits gs vs m in
      let i:=Allocation.fresh st m vs in let s:=Allocation.extend st m i vs0 in
      Forall2 (fun g v=>typeof v=tg_t (modglob_type g)) (mod_globals m) vs0 /\
      instantiation_spec.instantiate_globals hf h i hs s m vs0 /\
      instantiation_spec.instantiate_elem hf h i hs s m (elements gs vs m) /\
      instantiation_spec.instantiate_data hf h i hs s m (data gs vs m).
    Proof.
      intros [U [_ [_ [_ [_ [_ [_ [R W]]]]]]]] I gs vs0 i s.
      destruct (contexts _ _ _ U) as [fts [_ [G [E [D _]]]]].
      destruct (globals h hs st m vs is vs0 I G) as [V J].
      split;[exact V|]. split; [exact J|]. split.
      - unfold instantiation_spec.instantiate_elem,elements. apply mapped.
        intros [idx x fs] H. apply Forall_forall with (x:=Build_module_element idx x fs) in E,R;auto.
        destruct idx. destruct E as [C [T _]].
        exact (offset h hs st m vs is vs0 (ModuleTypes.env m is fts) _ x eq_refl I C R T).
      - unfold instantiation_spec.instantiate_data,data. apply mapped.
        intros [idx x bs] H. apply Forall_forall with (x:=Build_module_data idx x bs) in D,W;auto.
        destruct idx. destruct D as [C [T _]].
        exact (offset h hs st m vs is vs0 (ModuleTypes.env m is fts) _ x eq_refl I C W T).
    Qed.
  End Prepare.
End Initializer.
