(* SPDX-License-Identifier: Apache-2.0 *)
(* Refinement of actual WasmCert initialization by two sparse banks.
   An instance can import the sole table or memory at any store address. *)
From WAFER Require Export Materialize SparseBank.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module SparseSegments.
  Local Open Scope N_scope.
  Local Opaque mem_mk.
  Definition single (xs:list nat):=(length xs<=1)%nat.
  Lemma head xs j k:single xs -> nth_error xs j=Some k -> xs=[k].
  Proof.
    unfold single. destruct xs as [|x [|y ys]],j as [|[|j]];cbn;intros;try lia;congruence.
  Qed.
  Lemma replace {A} (xs:list A) d k y z:nth_error xs k=Some y ->
    Materialize.select d (seq.set_nth z xs k z) [k]=z.
  Proof.
    intro E. apply Materialize.selected.
    rewrite (proj2 (Variables.lookup_set _ _ _ (Variables.present _ _ _ E)) k),Nat.eqb_refl. reflexivity.
  Qed.
  Lemma bound a k j:a+N.of_nat k<=N.of_nat j -> (N.to_nat a+k<=j)%nat.
  Proof. lia. Qed.
  Lemma mapped {A B} (f:A->B) xs a ys:
    map f (PatchList.put xs a ys)=PatchList.put (map f xs) a (map f ys).
  Proof. unfold PatchList.put. now rewrite !map_app,firstn_map,skipn_map,map_length. Qed.
  Definition memory m:=map Linear.octet (ml_data (mem_data m)).
  Definition bytes d:=map Linear.octet (Segments.buffer d).
  Definition data (b:IndexRam.bank) n d:=IndexRam.fill b (N_of_int n) (bytes d).
  Definition entries i (f:funcelem->N) e:=map f (Segments.functions i e).
  (* Keep addresses binary even in the kernel. Converting the last
     table slot to Peano form would allocate over four billion nodes. *)
  Definition table i f b n e:=IndexRam.fill b (N_of_int n) (entries i f e).
  Lemma offset n:N_of_int n=N.of_nat (nat_of_int n).
  Proof. unfold N_of_int,nat_of_int. lia. Qed.
  Section Application.
    Context {hf:eqtype.Equality.type} (i:instance).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Definition heap (s:store):=Materialize.linear (s_mems s) i.
    Definition vector (s:store):=Materialize.dispatch (s_tables s) i.
    Definition mem_step (s:store) n d:=init_mem hf s i (N_of_int n) d.
    Definition tab_step (s:store) n e:=init_tab hf s i (nat_of_int n) e.
    Lemma write (s:store) n d:single (inst_memory i) -> Segments.mem_fit i s n d ->
      heap (mem_step s n d)=Segments.write (heap s) n d /\
      (N.to_nat (N_of_int n)+length (bytes d)<=length (memory (heap s)))%nat.
    Proof.
      destruct d as [[j] es bs]. intros F [k [t [J [E B]]]].
      pose proof (head _ _ _ F J) as A.
      unfold heap,mem_step,Materialize.linear,init_mem. cbn [moddata_data].
      rewrite (@nth_error_nth datatypes.memaddr _ _ _ 0%nat J),A,
        (@nth_error_nth _ _ _ _ dummy_mem E),MemoryStep.nat_pages.
      rewrite (Materialize.selected _ _ _ _ _ E). split.
      - cbn [s_mems]. rewrite (replace _ _ _ _ _ E),ssrnat.addnE. reflexivity.
      - unfold memory,bytes,Segments.buffer. rewrite !map_length.
        cbn [moddata_init] in *. unfold Declarations.len,memory_list.mem_length in B.
        apply bound. exact B.
    Qed.
    Lemma element (s:store) n e:single (inst_tab i) -> Segments.tab_fit i s n e ->
      vector (tab_step s n e)=Segments.copy i (vector s) n e /\
      (nat_of_int n+length (Segments.functions i e)<=length (table_data (vector s)))%nat.
    Proof.
      destruct e as [[j] es fs]. intros F [k [t [J [E B]]]].
      pose proof (head _ _ _ F J) as A.
      unfold vector,tab_step,Materialize.dispatch,init_tab. cbn [modelem_table].
      rewrite (@nth_error_nth datatypes.tableaddr _ _ _ 0%nat J),A,(@nth_error_nth _ _ _ _ dummy_table E).
      rewrite (Materialize.selected _ _ _ _ _ E). destruct t as [v mx]. split.
      - cbn [s_tables]. rewrite (replace _ _ _ _ _ E),ssrnat.addnE. reflexivity.
      - unfold Segments.functions,nat_of_int. rewrite map_length.
        cbn [table_data modelem_init] in *. unfold Declarations.len,N_of_int in B. lia.
    Qed.
    Lemma memory_fits (s u:store) n d:Segments.kept i s u ->
      Segments.mem_fit i s n d -> Segments.mem_fit i u n d.
    Proof.
      intros H. destruct d as [[j] es bs]. intros [k [t [E [F L]]]].
      destruct (Segments.memories_stay _ _ _ H _ _ F) as [t' [F' [A _]]].
      exists k,t'. split;[exact E|]. split;[exact F'|].
      unfold memory_list.mem_length in *. now rewrite A.
    Qed.
    Lemma table_fits (s u:store) n e:Segments.kept i s u ->
      Segments.tab_fit i s n e -> Segments.tab_fit i u n e.
    Proof.
      intros H. destruct e as [[j] es fs]. intros [k [t [E [F L]]]].
      destruct (Segments.tables_stay _ _ _ H _ _ F) as [t' [F' [A _]]].
      exists k,t'. split;[exact E|]. split;[exact F'|].
      unfold Declarations.len in *. now rewrite A.
    Qed.
    Definition mem_patch b ns ds:=fold_left (fun b row=>data b (fst row) (snd row)) (combine ns ds) b.
    Definition tab_patch f b ns es:=fold_left (fun b row=>table i f b (fst row) (snd row)) (combine ns es) b.
    Lemma updated m b n d:SparseBank.holds b 0 (memory m) ->
      (N.to_nat (N_of_int n)+length (bytes d)<=length (memory m))%nat ->
      SparseBank.holds (data b n d) 0 (memory (Segments.write m n d)).
    Proof.
      intros H L. unfold memory,Segments.write. cbn [mem_data ml_data]. rewrite mapped.
      unfold data. pose proof (SparseBank.overwrite b _ _ _ _ H L) as T.
      rewrite N2Nat.id in T. exact T.
    Qed.
    Lemma copied t b f n e:SparseBank.holds b (f None) (map f (table_data t)) ->
      (nat_of_int n+length (Segments.functions i e)<=length (table_data t))%nat ->
      SparseBank.holds (table i f b n e) (f None) (map f (table_data (Segments.copy i t n e))).
    Proof.
      intros H L. cbn [Segments.copy table_data]. rewrite mapped.
      unfold table. rewrite offset.
      apply SparseBank.overwrite;[exact H|]. now rewrite !map_length.
    Qed.
    Lemma heap_unchanged (s:store) n e:heap (tab_step s n e)=heap s.
    Proof.
      unfold heap,tab_step,init_tab. destruct (nth _ (s_tables s) _). reflexivity.
    Qed.
    Theorem initialize_data ns ds:single (inst_memory i) -> forall (s:store) b,
      Forall2 (Segments.mem_fit i s) ns ds ->
      SparseBank.holds b 0 (memory (heap s)) ->
      let u:=init_mems hf s i (map N_of_int ns) ds in
      SparseBank.holds (mem_patch b ns ds) 0 (memory (heap u)) /\ vector u=vector s.
    Proof.
      intros F. induction ns as [|n ns IH] in ds|-*;intros s b Q H;
        destruct ds as [|d ds];inversion Q as [|n0 d0 ns0 ds0 A G];subst.
      - exact (conj H eq_refl).
      - destruct (write _ _ _ F A) as [U V].
        apply (IH ds (mem_step s n d) (data b n d)).
        + eapply Forall2_impl;[|exact G]. intros k x.
          exact (memory_fits _ _ _ _ (Segments.memory_step _ _ _ _ _ (Segments.self _ _) A)).
        + rewrite U. exact (updated _ _ _ _ H V).
    Qed.
    Theorem initialize_table ns es f:single (inst_tab i) -> forall (s:store) b,
      Forall2 (Segments.tab_fit i s) ns es ->
      SparseBank.holds b (f None) (map f (table_data (vector s))) ->
      let u:=init_tabs hf s i (map nat_of_int ns) es in
      SparseBank.holds (tab_patch f b ns es) (f None) (map f (table_data (vector u))) /\ heap u=heap s.
    Proof.
      intros F. induction ns as [|n ns IH] in es|-*;intros s b Q H;
        destruct es as [|e es];inversion Q as [|n0 e0 ns0 es0 A G];subst.
      - exact (conj H eq_refl).
      - destruct (element _ _ _ F A) as [U V].
        cbv zeta. rewrite <-(heap_unchanged s n e).
        apply (IH es (tab_step s n e) (table i f b n e)).
        + eapply Forall2_impl;[|exact G]. intros k x.
          exact (table_fits _ _ _ _ (Segments.table_step _ _ _ _ _ (Segments.self _ _) A)).
        + rewrite U. exact (copied _ _ _ _ _ H V).
    Qed.
  End Application.
  Definition initialized_tables i f m:=tab_patch i f IndexRam.blank
    (Initializer.elements [] [] m) (mod_elem m).
  Definition initialized_memory m:=mem_patch IndexRam.blank (Initializer.data [] [] m) (mod_data m).
  Local Notation fresh:=empty_store_record.
  Definition instance m:=Allocation.fresh fresh m [].
  Definition before m:=Instantiate.before fresh m [].
  Definition after m:=Instantiate.after fresh m [].
  Lemma single_seq n:(n<=1)%nat -> single (List.seq 0 n).
  Proof. unfold single. now rewrite seq_length. Qed.
  Lemma singular m:(length (mod_tables m)<=1)%nat -> (length (mod_mems m)<=1)%nat ->
    single (inst_tab (instance m)) /\ single (inst_memory (instance m)).
  Proof. intros T M. split;apply single_seq;assumption. Qed.
  Theorem prepare m f:single (inst_tab (instance m)) -> single (inst_memory (instance m)) ->
    Instantiate.bounds fresh m []=true ->
    let i:=instance m in let v:=after m in
    SparseBank.holds (initialized_tables i f m) (f None) (map f (table_data (vector i v))) /\
    SparseBank.holds (initialized_memory m) 0 (memory (heap i v)).
  Proof.
    intros F G Q i v. apply andb_true_iff in Q as [T M].
    assert (A:SparseBank.holds IndexRam.blank (f None) (map f (table_data (vector i (before m))))).
    { unfold vector,i,instance,before,Instantiate.before,Allocation.extend,Allocation.fresh,
        Materialize.dispatch,Materialize.select.
      cbn [s_tables empty_store_record inst_tab Catalog.tables ext_tabs seq.pmap app].
      destruct (mod_tables m) as [|t ts];[now intros [|j] x W|].
      change (SparseBank.holds IndexRam.blank (f None) (map f (repeat None (N.to_nat (lim_min (tt_limits (modtab_type t))))))).
      rewrite map_repeat. apply SparseBank.uniform. }
    assert (B:SparseBank.holds IndexRam.blank 0 (memory (heap i (before m)))).
    { unfold heap,i,instance,before,Instantiate.before,Allocation.extend,Allocation.fresh,
        Materialize.linear,Materialize.select.
      cbn [s_mems empty_store_record inst_memory Catalog.memories ext_mems seq.pmap app].
      destruct (mod_mems m) as [|l ls];[now intros [|j] x W|].
      change (SparseBank.holds IndexRam.blank 0 (map Linear.octet (repeat Byte.zero (N.to_nat (page_size*lim_min l))))).
      rewrite map_repeat. apply SparseBank.uniform. }
    pose proof (Segments.init_table _ _ _ _ T) as U.
    apply Segments.tables in T. apply Segments.memories in M.
    destruct (initialize_table _ _ _ f F _ _ T A) as [L H].
    fold i in H.
    destruct (initialize_data i (Initializer.data [] [] m) (mod_data m) G _ IndexRam.blank
        (@Forall2_impl _ _ _ _ (fun n d=>memory_fits i _ _ n d U) _ _ M)
        ltac:(exact (eq_ind_r (fun r=>SparseBank.holds IndexRam.blank 0 (memory r)) B H))) as [D W].
    split;[|exact D].
    exact (eq_ind_r (fun t=>SparseBank.holds (initialized_tables i f m) (f None)
      (map f (table_data t))) L W).
  Qed.
End SparseSegments.
