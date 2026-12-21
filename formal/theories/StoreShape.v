(* SPDX-License-Identifier: Apache-2.0 *)
(* The module context describes actual addresses after allocation and
   every segment write. State explicitly the supported external stores. *)
From WAFER Require Export Segments.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module StoreShape.
  Module A:=Allocation.
  Module C:=Catalog.
  Module D:=Declarations.
  Module S0:=Segments.
  Local Open Scope N_scope.
  Definition small i t := D.len (table_data t)<2^32 /\ S0.closed i t.
  Definition tab i t ty := small i t /\ C.table t ty.
  Definition mem m ty := Rows.heap m /\ C.memory m ty.
  Lemma reflexive l : limit_match l l=true.
  Proof.
    destruct l as [a [b|]];unfold limit_match;cbn [lim_min lim_max];now rewrite !N.leb_refl.
  Qed.
  Lemma allocate_table i ty :
    Mvp.limit (2^32-1) (tt_limits ty) -> tab i (A.table ty) ty.
  Proof.
    intros [L _]. unfold tab,C.table,tab_typing,small,S0.closed,A.table,tab_size,D.len.
    destruct ty as [[lo hi] et]. cbn [tt_limits lim_max lim_min table_data table_max_opt] in *.
    rewrite repeat_length,N2Nat.id. split;[split;[lia|]|apply reflexive].
    apply Forall_forall;intros y H. apply repeat_spec in H. subst y. exact I.
  Qed.
  Lemma allocate_memory ty : Mvp.limit 65536 ty -> mem (mem_mk ty) ty.
  Proof.
    assert (L:memory_list.mem_length (mem_data (mem_mk ty))=lim_min ty*65536).
    { unfold mem_mk,memory_list.mem_length,memory_list.mem_make. cbn [mem_data ml_data].
      rewrite repeat_length,N2Nat.id. change page_size with 65536. apply N.mul_comm. }
    assert (V:mem_size (mem_mk ty)=lim_min ty).
    { unfold mem_size,operations.mem_length. rewrite L. apply N.div_mul. discriminate. }
    unfold mem,Rows.heap,C.memory,mem_typing. rewrite V,L.
    unfold Linear.limit. destruct ty as [lo [hi|]];cbn [Linear.limit mem_mk lim_max lim_min mem_max_opt Mvp.limit];
      intros [H K];split;try apply reflexive;repeat split;try reflexivity;try lia.
    all:cbn [lim_min lim_max] in H,K;lia.
  Qed.
  Lemma tab_kept i x y t : S0.table i x y -> tab i x t -> tab i y t.
  Proof.
    intros [L [M H]] [[B P] T]. unfold tab,C.table,tab_typing,small,D.len,tab_size in *.
    rewrite L,M. auto.
  Qed.
  Lemma mem_kept x y t : S0.memory_ok x y -> mem x t -> mem y t.
  Proof.
    intros H [M T]. destruct (S0.preserve _ _ H) as [L [_ P]].
    split;[auto|]. unfold C.memory,mem_typing. now rewrite L,(proj2 (proj2 H)).
  Qed.
  Lemma globals gs vs :
    Forall2 (fun g v=>typeof v=tg_t (modglob_type g)) gs vs ->
    Forall2 C.glob (map A.glob (combine gs vs)) (gather_m_g_types gs).
  Proof.
    intro T. induction T;[constructor|]. constructor;[split;[assumption|reflexivity]|exact IHT].
  Qed.
  Lemma transform {A B} (xs:list A) (ts:list B) addrs us (P Q:A->B->Prop) (R:A->Prop) :
    Forall2 (C.entry xs P) addrs ts ->
    (forall k x,In k addrs -> nth_error xs k=Some x -> R x) ->
    (forall x t,R x -> P x t -> Q x t) ->
    Forall2 (C.entry (xs++us) Q) addrs ts.
  Proof.
    intros H V L. apply A.preserve. induction H as [|k t ks ts [x [E Y]] H IH];[constructor|].
    constructor.
    - exists x. split;[exact E|apply L;[eapply V;[now left|exact E]|exact Y]].
    - apply IH. intros i y I A0. exact (V _ _ (or_intror I) A0).
  Qed.
  Section Storage.
    Context {hf:eqtype.Equality.type}.
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Record external (s:store) m vs : Prop := {
      imported_memory:forall k y,In k (C.memories vs) -> nth_error (s_mems s) k=Some y ->
        Rows.heap y;
      imported_table:forall k y,In k (C.tables vs) -> nth_error (s_tables s) k=Some y ->
        small (A.fresh s m vs) y
    }.
    Record shape (s:store) i c : Prop := {
      types:inst_types i=tc_types_t c;
      funcs:Forall2 (C.entry (s_funcs s) (@C.func hf)) (inst_funcs i) (tc_func_t c);
      tables:Forall2 (C.entry (s_tables s) (tab i)) (inst_tab i) (tc_table c);
      memories:Forall2 (C.entry (s_mems s) mem) (inst_memory i) (tc_memory c);
      globs:Forall2 (C.entry (s_globals s) C.glob) (inst_globs i) (tc_global c)
    }.
    Lemma retain (s u:store) i c : S0.kept i s u -> shape s i c -> shape u i c.
    Proof.
      intros [F G T M] [TY L K I J]. constructor.
      - exact TY.
      - now rewrite F.
      - exact (PatchList.move _ _ _ _ _ _ (tab_kept i) T K).
      - exact (PatchList.move _ _ _ _ _ _ mem_kept M I).
      - now rewrite G.
    Qed.
    Lemma typed_native (i:instance) c f t :
      inst_types i=tc_types_t c -> module_func_typing c f t -> @C.func hf (A.native i f) t.
    Proof.
      destruct f as [[k] ts es], t as [ps rs]. intros E [_ [H _]].
      unfold A.native,C.func. cbn [modfunc_type cl_type]. rewrite E. now apply Catalog.same_type.
    Qed.
    Lemma created (s:store) m vs is es fts gvs :
      Mvp.typing m is es -> Forall2 (external_typing hf s) vs is -> external s m vs ->
      ModuleTypes.declared m is fts ->
      Forall2 (fun g v=>typeof v=tg_t (modglob_type g)) (mod_globals m) gvs ->
      let i:=A.fresh s m vs in shape (A.extend s m i gvs) i (ModuleTypes.env m is fts).
    Proof.
      intros [_ [_ [_ [_ [BT [BM _]]]]]] L [M T] F G i.
      unfold Mvp.tables in BT. unfold Mvp.memories in BM.
      rewrite Forall_app in BT,BM. destruct BT as [_ BT]. destruct BM as [_ BM].
      destruct (C.components _ _ _ L) as [IF [IT [IM IG]]].
      constructor;[reflexivity| | | | ];
        cbn [A.extend s_funcs s_globals s_mems s_tables i A.fresh inst_funcs inst_tab
          inst_memory inst_globs ModuleTypes.env tc_func_t tc_table tc_memory tc_global];
        apply Forall2_app.
      - now apply A.preserve.
      - pose proof (A.paired (A.native i) _ (@C.func hf) _ _
          (fun x y h=>typed_native i (ModuleTypes.env m is fts) x y eq_refl h) F) as K.
        pose proof (A.addresses (s_funcs s) _ _ _ K) as L0. now rewrite map_length in L0.
      - eapply (transform _ _ _ _ _ _ _ IT T);intros;now split.
      - pose proof (A.enumerate A.table (tab i) (map modtab_type (mod_tables m))
          (fun t H=>allocate_table i t (proj1 (Forall_forall _ _) BT t H))) as K.
        pose proof (A.addresses (s_tables s) _ _ _ K) as L0. now rewrite !map_length in L0.
      - eapply (transform _ _ _ _ _ _ _ IM M);intros;now split.
      - pose proof (A.enumerate mem_mk mem (mod_mems m)
          (fun t H=>allocate_memory t (proj1 (Forall_forall _ _) BM t H))) as K.
        pose proof (A.addresses (s_mems s) _ _ _ K) as L0. now rewrite map_length in L0.
      - now apply A.preserve.
      - pose proof (A.addresses (s_globals s) _ _ _ (globals _ _ G)) as K.
        pose proof (@instantiation_properties.Forall2_length _ _ _ _ _ G) as H.
        now rewrite map_length,combine_length,<-H,Nat.min_id in K.
    Qed.
    Theorem installed h (hs:eqtype.Equality.sort (@host_state hf h)) (s:store) m vs is es fts :
      Mvp.typing m is es -> Forall2 (external_typing hf s) vs is -> external s m vs ->
      ModuleTypes.declared m is fts -> Instantiate.bounds s m vs=true ->
      shape (Instantiate.after s m vs) (A.fresh s m vs) (ModuleTypes.env m is fts).
    Proof.
      intros U L E F B. apply (retain _ _ _ _ (S0.applied s m vs B)).
      apply (created _ _ _ _ _ _ _ U L E F).
      exact (proj1 (Initializer.initialized h hs s m vs is es U L)).
    Qed.
  End Storage.
End StoreShape.
