(* SPDX-License-Identifier: Apache-2.0 *)
(* Validate initializers and segment placement without allocating a
   potentially four GiB list. Only imported globals and actual dimensions
   are needed. Arithmetic on endpoints does not wrap at 32 bits. *)
From Sable Require Export Claims.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
Module Compact.
  Local Open Scope N_scope.
  Module C:=Catalog.
  Module A:=Allocation.
  Module I:=Initializer.
  Module D:=Declarations.
  Module U:=Claims.
  Definition value_of gs es :=
    match es with
    | [BI_const v]=>v
    | [BI_get_global k]=>
        match nth_error gs k with Some g=>g_val g|_=>VAL_int32 I.zero end
    | _=>VAL_int32 I.zero end.
  Definition constants us := map snd (U.globals us).
  Definition tables us m := map snd (U.tables us) ++ map (fun t=>tt_limits (modtab_type t)) (mod_tables m).
  Definition memories us m := map snd (U.memories us) ++ mod_mems m.
  Definition inits us m :=
    map (fun g=>value_of (constants us) (modglob_init g)) (mod_globals m).
  Definition elements us m :=
    map (fun e=>I.as_i32 (value_of (constants us) (modelem_offset e))) (mod_elem m).
  Definition data us m :=
    map (fun e=>I.as_i32 (value_of (constants us) (moddata_offset e))) (mod_data m).
  Definition fits (ls:list datatypes.limits) j scale z :=
    match nth_error ls j with
    | Some l=>z<=?lim_min l*scale
    | None=>false end.
  Definition tab_ok ls n e :=
    let '(Mk_tableidx j):=modelem_table e in
    fits ls j 1 (N_of_int n+D.len (modelem_init e)).
  Definition mem_ok ls n e :=
    let '(Mk_memidx j):=moddata_data e in
    fits ls j 65536 (N_of_int n+D.len (moddata_init e)).
  Definition bounds us m :=
    seq.all2 (tab_ok (tables us m)) (elements us m) (mod_elem m) &&
    seq.all2 (mem_ok (memories us m)) (data us m) (mod_data m).
  Lemma read gs js cs es :
    Forall2 (C.entry gs eq) js cs -> value_of cs es=I.eval gs js es.
  Proof.
    intros G. destruct es as [|op [|x xs]];[reflexivity| |destruct op;reflexivity].
    destruct op;try reflexivity. cbn [value_of I.eval].
    match goal with |-context [nth_error js ?k]=>destruct (nth_error js k) as [j|] eqn:E end.
    - destruct (C.left _ _ _ _ _ G E) as [g [L [y [J ->]]]]. now rewrite L,J.
    - match goal with |-context [nth_error cs ?k]=>destruct (nth_error cs k) eqn:T end;
        [|reflexivity]. destruct (C.right _ _ _ _ _ G T) as [j [J _]]. congruence.
  Qed.
  Lemma table_space ts :
    Forall2 (fun t l=>U.tabdim t=l) (map A.table ts) (map tt_limits ts).
  Proof.
    induction ts as [|[[lo hi] et] ts IH];constructor; [|exact IH].
    unfold U.tabdim,A.table,tab_size. cbn [tt_limits lim_max lim_min table_data table_max_opt].
    now rewrite repeat_length,N2Nat.id.
  Qed.
  Lemma memory_space ms : Forall2 U.describes_mem (map mem_mk ms) ms.
  Proof.
    apply A.enumerate. intros ty _.
    assert (L:memory_list.mem_length (mem_data (mem_mk ty))=lim_min ty*65536).
    { unfold mem_mk,memory_list.mem_length,memory_list.mem_make. cbn [mem_data ml_data].
      rewrite repeat_length,N2Nat.id. change page_size with 65536. apply N.mul_comm. }
    assert (V:mem_size (mem_mk ty)=lim_min ty).
    { unfold mem_size,operations.mem_length. rewrite L. apply N.div_mul. discriminate. }
    unfold U.describes_mem,U.memdim,U.whole. rewrite V,L. destruct ty. auto.
  Qed.
  Lemma space {T} (size:T->N) (P:T->datatypes.limits->Prop) xs js ls j scale z :
    (forall t l,P t l -> size t=lim_min l*scale) ->
    Forall2 (C.entry xs P) js ls ->
    (fits ls j scale z=true <->
      exists k t,nth_error js j=Some k /\ nth_error xs k=Some t /\ z<=size t).
  Proof.
    intros D0 R. unfold fits. split.
    - destruct (nth_error ls j) as [l|] eqn:E;[|discriminate].
      destruct (C.right _ _ _ _ _ R E) as [k [J [t [K H]]]].
      intro L;exists k,t. rewrite (D0 _ _ H). split;[exact J|]. split;[exact K|now apply N.leb_le].
    - intros [k [t [J [K H]]]].
      destruct (C.left _ _ _ _ _ R J) as [l [E [u [F G]]]].
      assert (u=t) by congruence. subst u. rewrite E,<- (D0 _ _ G). now apply N.leb_le.
  Qed.
  Section Correct.
    Context {hf:eqtype.Equality.type}.
    Variable s:store_record (eqtype.Equality.sort hf).
    Variable d:Catalog.directory.
    Variable e:U.env.
    Variable vs:list v_ext.
    Variable us:list U.slot.
    Hypothesis R:Forall2 (U.refers s d e) vs us.
    Lemma values m :
      inits us m=I.inits (s_globals s) vs m /\
      elements us m=I.elements (s_globals s) vs m /\
      data us m=I.data (s_globals s) vs m.
    Proof.
      destruct (U.projections _ _ _ _ _ R) as [_ [_ [_ G]]].
      unfold inits,elements,data,I.inits,I.elements,I.data,constants.
      repeat split;apply map_ext;intro x;now rewrite (read _ _ _ _ G).
    Qed.
    Lemma sizes m :
      let i:=A.fresh s m vs in
      let u:=Instantiate.before s m vs in
      Forall2 (C.entry (s_tables u) (fun t l=>U.tabdim t=l)) (inst_tab i) (tables us m) /\
      Forall2 (C.entry (s_mems u) U.describes_mem) (inst_memory i) (memories us m).
    Proof.
      destruct (U.projections _ _ _ _ _ R) as [_ [T [M _]]].
      cbn [Instantiate.before A.extend s_tables s_mems A.fresh inst_tab inst_memory].
      unfold tables,memories. split;apply Forall2_app; try (apply A.preserve;assumption).
      - replace (length (mod_tables m)) with (length (map A.table (map modtab_type (mod_tables m))))
          by now rewrite !map_length.
        apply A.addresses. rewrite <-(map_map modtab_type tt_limits). apply table_space.
      - replace (length (mod_mems m)) with (length (map mem_mk (mod_mems m)))
          by now rewrite map_length.
        apply A.addresses. apply memory_space.
    Qed.
    Theorem checked m : bounds us m=Instantiate.bounds s m vs.
    Proof.
      unfold bounds,Instantiate.bounds. destruct (values m) as [_ [X Y]].
      rewrite X,Y. destruct (sizes m) as [T M].
      f_equal; apply eq_true_iff_eq; [rewrite Segments.tables|rewrite Segments.memories].
      - apply C.all2. intros n [[j] es fs]. cbn [tab_ok Segments.tab_fit modelem_table].
        eapply (space (fun t=>D.len (table_data t))); [|exact T]. intros t l <-. unfold U.tabdim. cbn [lim_min].
        now rewrite N.mul_1_r.
      - apply C.all2. intros n [[j] es bs]. cbn [mem_ok Segments.mem_fit moddata_data].
        eapply (space (fun m=>memory_list.mem_length (mem_data m))); [|exact M]. intros t l [<- H]. exact H.
    Qed.
  End Correct.
(* A compact prediction can be checked before any real allocation. *)
  Inductive prediction :=
  | Rejected (r:Install.reason)
  | Prepared (b:Binary.file) (is es:list extern_t) (slots:list U.slot).
  Definition predict e cap xs :=
    match Mvp.examine cap xs with
    | Mvp.Malformed=>Rejected Install.BadBytes
    | Mvp.Invalid _=>Rejected Install.Invalid
    | Mvp.Locals _=>Rejected Install.Exhausted
    | Mvp.Valid b is es=>
      match U.link e (Binary.ast b) is with
      | None=>Rejected Install.Unlinked
      | Some us=>if bounds us (Binary.ast b) then Prepared b is es us
                 else Rejected Install.Segment end end.
  Section Spec.
    Context {hf:eqtype.Equality.type}.
    Variable s:store_record (eqtype.Equality.sort hf).
    Variable d:Catalog.directory.
    Variable e:U.env.
    Hypothesis H:U.synced s d e.
    Definition exact cap xs p :=
      match p with
      | Rejected r=>Install.run s d cap xs=Install.Failed r
      | Prepared b is es us=>exists vs,
        Forall2 (U.refers s d e) vs us /\ U.link e (Binary.ast b) is=Some us /\
        Install.run s d cap xs=Install.Success b is es vs (Instantiate.built s (Binary.ast b) vs)
      end.
    Theorem predicts cap xs : exact cap xs (predict e cap xs).
    Proof.
      unfold predict,exact,Install.run.
      destruct (Mvp.examine cap xs) as [|b|b|b is es];try reflexivity.
      unfold Install.finish. pose proof (U.linking _ _ _ (Binary.ast b) is H) as R.
      destruct (C.link s d _ is) as [vs|],(U.link e _ is) as [us|] eqn:L;
        try contradiction;try reflexivity.
      unfold Instantiate.run. rewrite (checked _ _ _ _ _ R).
      destruct (Instantiate.bounds _ _ _); [exists vs;auto|reflexivity].
    Qed.
    Theorem decides cap xs p : predict e cap xs=p <-> exact cap xs p.
    Proof.
      split;[intros <-;apply predicts|].
      pose proof (predicts cap xs) as Q.
      destruct p,(predict e cap xs); cbn [exact] in *;intro Y;
        repeat match goal with X:ex _ |- _=>destruct X as [? [? [? ?]]] end;
        congruence.
    Qed.
  End Spec.
End Compact.
