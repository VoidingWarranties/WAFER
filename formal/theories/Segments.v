(* SPDX-License-Identifier: Apache-2.0 *)
(* Bulk initialization respects all prechecked lengths even if
   multiple active segments overlap or write imported storage. *)
From Sable Require Export PatchList.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module Segments.
  Module D:=Declarations.
  Module P:=PatchList.
  Local Open Scope N_scope.
  Definition resident i (v:funcelem) :=
    match v with None=>True|Some x=>In x (inst_funcs i) end.
  Definition closed i t := Forall (resident i) (table_data t).
  Definition table i t t' :=
    length (table_data t')=length (table_data t) /\ table_max_opt t'=table_max_opt t /\
    (closed i t -> closed i t').
  Definition memory_ok m m' :=
    length (ml_data (mem_data m'))=length (ml_data (mem_data m)) /\
    ml_init (mem_data m')=ml_init (mem_data m) /\ mem_max_opt m'=mem_max_opt m.
  Lemma preserve m m' : memory_ok m m' ->
    mem_size m'=mem_size m /\ Linear.limit m'=Linear.limit m /\ (Rows.heap m -> Rows.heap m').
  Proof.
    intros [L [G M]]. unfold Rows.heap,Linear.limit,mem_size,operations.mem_length,memory_list.mem_length.
    now rewrite L,G,M.
  Qed.
  Definition functions i e:=map
    (fun x=>nth_error (inst_funcs i) (match x with Mk_funcidx j=>j end)) (modelem_init e).
  Lemma refer i e : Forall (resident i) (functions i e).
  Proof.
    apply Forall_forall. intros y H. apply in_map_iff in H as [[j] [<- H]].
    unfold resident. destruct (nth_error (inst_funcs i) j) eqn:L;[eapply nth_error_In;eauto|exact I].
  Qed.
  Definition copy i t n e := Build_tableinst
    (P.put (table_data t) (nat_of_int n) (functions i e)) (table_max_opt t).
  Definition buffer d:=map bytes.compcert_byte_of_byte (moddata_init d).
  Definition write m n d :=
    Build_memory (Build_memory_list (ml_init (mem_data m))
      (P.put (ml_data (mem_data m)) (N.to_nat (N_of_int n)) (buffer d))) (mem_max_opt m).
  Lemma copied i t n e :
    N_of_int n+D.len (modelem_init e)<=D.len (table_data t) -> table i t (copy i t n e).
  Proof.
    intro H. unfold table,closed,copy. cbn [table_data table_max_opt].
    split;[|split;[reflexivity|intro U;apply P.all;[assumption|apply refer]]].
    apply P.length_ok. unfold functions. rewrite map_length.
    unfold D.len,N_of_int in H. unfold nat_of_int. lia.
  Qed.
  Lemma written m n d :
    N_of_int n+D.len (moddata_init d)<=memory_list.mem_length (mem_data m) -> memory_ok m (write m n d).
  Proof.
    intro H. split;[|now split]. apply P.length_ok. unfold buffer. rewrite map_length.
    unfold D.len,memory_list.mem_length in H. lia.
  Qed.
  Section Bulk.
    Context {hf:eqtype.Equality.type}.
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Variable i:instance.
    Record kept (s u:store) : Prop := {
      functions_stay:s_funcs u=s_funcs s;
      globals_stay:s_globals u=s_globals s;
      tables_stay:P.follow (table i) (s_tables s) (s_tables u);
      memories_stay:P.follow memory_ok (s_mems s) (s_mems u)
    }.
    Lemma self s : kept s s.
    Proof. constructor;try reflexivity;apply P.same;intro;repeat split;auto. Qed.
    Lemma join u v w : kept u v -> kept v w -> kept u w.
    Proof.
      intros [F G T M] [F' G' T' M']. constructor;try congruence.
      - eapply P.chain;[|exact T|exact T']. unfold table;intros. intuition congruence.
      - eapply P.chain;[|exact M|exact M']. unfold memory_ok;intros. intuition congruence.
    Qed.
    Definition tab_fit (s:store) n e :=
      let '(Mk_tableidx j):=modelem_table e in
      exists k t,nth_error (inst_tab i) j=Some k /\ nth_error (s_tables s) k=Some t /\
        N_of_int n+D.len (modelem_init e)<=D.len (table_data t).
    Definition mem_fit (s:store) n d :=
      let '(Mk_memidx j):=moddata_data d in
      exists k m,nth_error (inst_memory i) j=Some k /\ nth_error (s_mems s) k=Some m /\
        N_of_int n+D.len (moddata_init d)<=memory_list.mem_length (mem_data m).
    Lemma tables (s:store) m ns :
      check_bounds_elem hf i s m ns=true <-> Forall2 (tab_fit s) ns (mod_elem m).
    Proof.
      unfold check_bounds_elem. apply Catalog.all2.
      intros n [[j] es fs]. cbn [tab_fit modelem_table modelem_init].
      split.
      - destruct (nth_error (inst_tab i) j) as [k|];[|discriminate].
        destruct (nth_error (s_tables s) k) as [t|] eqn:E;[|discriminate].
        intro H. exists k,t. split;[reflexivity|]. split;[exact E|now apply N.leb_le].
      - intros [k [t [H [E L]]]]. rewrite H,E. now apply N.leb_le.
    Qed.
    Lemma memories (s:store) m ns :
      check_bounds_data hf i s m ns=true <-> Forall2 (mem_fit s) ns (mod_data m).
    Proof.
      unfold check_bounds_data. apply Catalog.all2.
      intros n [[j] es bs]. cbn [mem_fit moddata_data moddata_init].
      split.
      - destruct (nth_error (inst_memory i) j) as [k|];[|discriminate].
        destruct (nth_error (s_mems s) k) as [t|] eqn:E;[|discriminate].
        intro H. exists k,t. split;[reflexivity|]. split;[exact E|now apply N.leb_le].
      - intros [k [t [H [E L]]]]. rewrite H,E. now apply N.leb_le.
    Qed.
    Lemma table_step s u n e : kept s u -> tab_fit s n e ->
      kept u (init_tab hf u i (nat_of_int n) e).
    Proof.
      intros [_ _ T _]. destruct e as [[j] es fs].
      intros [k [t [J [E L]]]]. destruct (T _ _ E) as [t' [E' [K _]]].
      unfold init_tab. cbn [modelem_table].
      rewrite (@nth_error_nth datatypes.tableaddr _ _ _ 0%nat J),(@nth_error_nth _ _ _ _ dummy_table E').
      destruct t' as [data mx]. constructor;try reflexivity;cbn [s_tables s_mems].
      - eapply P.change;[intro;unfold table;auto|exact E'|].
        rewrite ssrnat.addnE. unfold ssrnat.addn_rec.
        apply (copied i (Build_tableinst data mx) n (Build_module_element (Mk_tableidx j) es fs)).
        unfold D.len in *. cbn [table_data] in *. now rewrite K.
      - apply P.same. intro;unfold memory_ok;auto.
    Qed.
    Lemma memory_step s u n d : kept s u -> mem_fit s n d ->
      kept u (init_mem hf u i (N_of_int n) d).
    Proof.
      intros [_ _ _ M]. destruct d as [[j] es bs].
      intros [k [m [J [E L]]]]. destruct (M _ _ E) as [m' [E' [K _]]].
      unfold init_mem. cbn [moddata_data].
      rewrite (@nth_error_nth datatypes.memaddr _ _ _ 0%nat J),(@nth_error_nth _ _ _ _ dummy_mem E'),
              MemoryStep.nat_pages.
      constructor;try reflexivity;cbn [s_tables s_mems].
      - apply P.same. intro;unfold table;auto.
      - eapply P.change;[intro;unfold memory_ok;auto|exact E'|].
        rewrite ssrnat.addnE. unfold ssrnat.addn_rec.
        apply (written m' n (Build_module_data (Mk_memidx j) es bs)). unfold memory_list.mem_length in *. now rewrite K.
    Qed.
    Lemma init_table s m ns :
      check_bounds_elem hf i s m ns=true ->
      kept s (init_tabs hf s i (map nat_of_int ns) (mod_elem m)).
    Proof.
      rewrite tables. intro H. unfold init_tabs. rewrite P.zip.
      exact (P.fold (fun n x=>(nat_of_int n,x))
        (fun v '(j,y)=>init_tab hf v i j y) kept tab_fit s ns _ self join table_step H).
    Qed.
    Lemma init_memory s u m ns :
      kept s u -> check_bounds_data hf i s m ns=true ->
      kept u (init_mems hf u i (map N_of_int ns) (mod_data m)).
    Proof.
      rewrite memories. intros U H.
      assert (K:Forall2 (mem_fit u) ns (mod_data m)).
      { eapply Forall2_impl;[|exact H]. intros n [[j] es bs] [k [t [E [F L]]]].
        destruct (memories_stay _ _ U _ _ F) as [t' [F' [A _]]].
        exists k,t'. split;[exact E|]. split;[exact F'|].
        unfold memory_list.mem_length in *. now rewrite A. }
      unfold init_mems. rewrite P.zip.
      exact (P.fold (fun n x=>(N_of_int n,x))
        (fun v '(j,y)=>init_mem hf v i j y) kept mem_fit u ns _ self join memory_step K).
    Qed.
  End Bulk.
  Theorem applied {hf:eqtype.Equality.type} (st:store_record (eqtype.Equality.sort hf)) m vs :
    Instantiate.bounds st m vs=true ->
    kept (Allocation.fresh st m vs) (Instantiate.before st m vs) (Instantiate.after st m vs).
  Proof.
    unfold Instantiate.bounds,Instantiate.after. rewrite andb_true_iff. intros [E D0].
    pose proof (init_table _ _ _ _ E) as Q. exact (join _ _ _ _ Q (init_memory _ _ _ _ _ Q D0)).
  Qed.
End Segments.
