(* SPDX-License-Identifier: Apache-2.0 *)
(* The converse of WasmCert's module_type_checker_sound. Separate
   the MVP restrictions missing from both judgments in this revision. *)
From Wasm Require Import datatypes operations typing instantiation_spec instantiation_func
  interp_instantiate_sound type_checker_reflects_typing.
From WAFER Require Export Binary.
From Coq Require Import List NArith Bool Lia.
Import ListNotations.
Module ModuleTypes.
  Lemma collect {A B} (f:A->option B) xs ys :
    list_extra.those (map f xs)=Some ys <-> Forall2 (fun x y => f x=Some y) xs ys.
  Proof.
    rewrite <- list_extra.those_those0. revert ys. induction xs as [|x xs IH]; intros ys.
    - split; intro H; inversion H; constructor.
    - cbn [map list_extra.those0]. split.
      + destruct (f x) eqn:E; try discriminate.
        destruct (list_extra.those0 (map f xs)) eqn:T; try discriminate.
        intro H; inversion H; constructor; [assumption|apply IH; reflexivity].
      + intro H; inversion H; subst. match goal with
        | H:f x=Some ?y, T:Forall2 _ xs ?zs |- _ => rewrite H,(proj2 (IH zs) T) end.
        reflexivity.
  Qed.
  Lemma all {A} (f:A->bool) xs : seq.all f xs=true <-> Forall (fun x=>f x=true) xs.
  Proof.
    induction xs; cbn [seq.all]; [split;constructor|].
    rewrite andb_true_iff,IHxs. split; [intros []|intros H; inversion H]; auto.
  Qed.
  Lemma import_type c x y :
    module_import_typing c x y=true ->
    module_import_typer (tc_types_t c) x = Some y.
  Proof.
    destruct x as [i|t|m|g],y; cbn [module_import_typing module_import_typer];
      try discriminate; rewrite ?andb_true_iff.
    - intros [E H]. rewrite E. destruct (nth_error (tc_types_t c) i);
        try discriminate. rewrite (ssrbool.elimT eqtype.eqP H); reflexivity.
    - intros [E H]. rewrite H,(ssrbool.elimT eqtype.eqP E); reflexivity.
    - intros [E H]. rewrite H,(ssrbool.elimT eqtype.eqP E); reflexivity.
    - intro H. rewrite (ssrbool.elimT eqtype.eqP H); reflexivity.
  Qed.
  Lemma export_type c x y :
    module_export_typing c x y=true -> module_export_typer c x=Some y.
  Proof.
    destruct x as [[i]|[i]|[i]|[i]],y; cbn [module_export_typing module_export_typer];
      try discriminate; rewrite andb_true_iff; intros [E H]; rewrite E;
      match type of H with context [nth_error ?xs i] => destruct (nth_error xs i) end;
      try discriminate; rewrite (ssrbool.elimT eqtype.eqP H); reflexivity.
  Qed.
  Lemma func c x y : tc_local c=[] -> tc_label c=[] ->
    module_func_typing c x y ->
    gather_m_f_type (tc_types_t c) x=Some y /\ module_func_type_checker c x=true.
  Proof.
    destruct x as [[i] loc es],y as [ps rs]. intros L B [H [E T]].
    unfold gather_m_f_type,module_func_type_checker. cbn [modfunc_type].
    rewrite H,(@nth_error_nth' _ _ _ (Tf [] []) (ssrbool.elimT ssrnat.ltP H)).
    rewrite (ssrbool.elimT eqtype.eqP E), L,B.
    split; [reflexivity|apply (ssrbool.introT (b_e_type_checker_reflects_typing _ _ _));exact T].
  Qed.
  Lemma glob c x y : module_glob_typing c x y ->
    modglob_type x=y /\ module_glob_type_checker c x=true.
  Proof.
    destruct x; intros [H [E T]]. subst. split; [reflexivity|].
    unfold module_glob_type_checker. rewrite H.
    apply (ssrbool.introT (b_e_type_checker_reflects_typing _ _ _));exact T.
  Qed.
  Lemma elem c x : module_elem_typing c x -> module_elem_type_checker c x=true.
  Proof.
    destruct x as [[i] es init]. intros [H [T [B A]]].
    unfold module_elem_type_checker. rewrite H,B,A,
      (ssrbool.introT (b_e_type_checker_reflects_typing _ _ _) T). reflexivity.
  Qed.
  Lemma data c x : module_data_typing c x -> module_data_type_checker c x=true.
  Proof.
    destruct x as [[i] es init]. intros [H [T B]].
    unfold module_data_type_checker. rewrite H,B,
      (ssrbool.introT (b_e_type_checker_reflects_typing _ _ _) T). reflexivity.
  Qed.
  Lemma funcs c xs ys : tc_local c=[] -> tc_label c=[] ->
    Forall2 (module_func_typing c) xs ys ->
    gather_m_f_types (tc_types_t c) xs=Some ys /\ seq.all (module_func_type_checker c) xs=true.
  Proof.
    intros L B Fs. unfold gather_m_f_types. rewrite collect,all.
    induction Fs as [|x y xs ys H F [IH1 IH2]]; [split;constructor|].
    destruct (func _ _ _ L B H). split; constructor; assumption.
  Qed.
  Lemma globs c xs ys : Forall2 (module_glob_typing c) xs ys ->
    gather_m_g_types xs=ys /\ seq.all (module_glob_type_checker c) xs=true.
  Proof.
    unfold gather_m_g_types. rewrite all. intro G.
    induction G as [|x y xs ys H G [IH1 IH2]]; [split;constructor|].
    destruct (glob _ _ _ H). split; [cbn [map];congruence|constructor;assumption].
  Qed.
  Lemma imports c xs ys :
    Forall2 (fun x y => module_import_typing c (imp_desc x) y=true) xs ys ->
    module_imports_typer (tc_types_t c) xs=Some ys.
  Proof.
    unfold module_imports_typer. rewrite collect.
    intro H. exact (Forall2_impl _ (fun a b h => import_type c (imp_desc a) b h) H).
  Qed.
  Lemma exports c xs ys :
    Forall2 (fun x y => module_export_typing c (modexp_desc x) y=true) xs ys ->
    module_exports_typer c xs=Some ys.
  Proof.
    unfold module_exports_typer. rewrite collect.
    intro H. exact (Forall2_impl _ (fun a b h => export_type c (modexp_desc a) b h) H).
  Qed.
  Definition env m imps fts :=
    Build_t_context (mod_types m) (ext_t_funcs imps ++ fts)
      (ext_t_globs imps ++ gather_m_g_types (mod_globals m))
      (ext_t_tabs imps ++ map modtab_type (mod_tables m))
      (ext_t_mems imps ++ mod_mems m) [] [] None.
  Definition restricted imps :=
    Build_t_context [] [] (ext_t_globs imps) [] [] [] [] None.
  Definition declared m imps fts :=
    Forall2 (module_func_typing (env m imps fts)) (mod_funcs m) fts.
  Lemma typed m imps exps : module_typing m imps exps ->
    exists fts,
    gather_m_f_types (mod_types m) (mod_funcs m)=Some fts /\
    declared m imps fts /\
    Forall2 (module_glob_typing (restricted imps)) (mod_globals m) (gather_m_g_types (mod_globals m)) /\
    module_type_checker m=Some (imps,exps).
  Proof.
    destruct m as [tys fs ts ms gs els ds st is es].
    intros (fts&gts&F&T&M&G&E&D&S&I&X).
    destruct (globs _ _ _ G) as [Hg Ag]. subst gts.
    match type of F with Forall2 (module_func_typing ?c) _ _ =>
      destruct (funcs c _ _ eq_refl eq_refl F) as [Hf Af] end.
    pose proof (imports _ _ _ I) as Hi. pose proof (exports _ _ _ X) as Hx.
    cbn [tc_types_t] in Hf,Hi.
    exists fts. split;[exact Hf|]. split;[exact F|]. split; [exact G|].
    unfold module_type_checker. rewrite Hf,Hi.
    unfold module_tab_type_checker,module_memory_type_checker,module_start_type_checker.
    rewrite Af,T,M,Ag,Hx.
    rewrite (proj2 (all _ _) (Forall_impl _ (elem _ ) E)),
      (proj2 (all _ _) (Forall_impl _ (data _ ) D)),S. reflexivity.
  Qed.
  Theorem exact m imps exps :
    module_type_checker m=Some (imps,exps) <-> module_typing m imps exps.
  Proof.
    split; [apply module_type_checker_sound|].
    intros H; destruct (typed _ _ _ H) as (?&_&_&_&E). exact E.
  Qed.
End ModuleTypes.
