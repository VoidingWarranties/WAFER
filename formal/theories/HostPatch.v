(* SPDX-License-Identifier: Apache-2.0 *)
(* The executable uses addresses and limits, never the modeled arrays.
   Every store position can have a different limit or initial value. *)
From WAFER Require Export SparseSegments HostFit HostLink.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module HostPatch.
  Local Open Scope N_scope.
  Import HostPool.
  Definition instance p m vs:=Build_instance (mod_types m)
    (Catalog.functions vs++List.seq (length (funcs p)) (length (mod_funcs m)))
    (Catalog.tables vs++List.seq (length (tabs p)) (length (mod_tables m)))
    (Catalog.memories vs++List.seq (length (mems p)) (length (mod_mems m)))
    (Catalog.globals vs++List.seq (length (globs p)) (length (mod_globals m))).
  Definition initial p m vs:=Instantiate.before (state p) m vs.
  Definition final p m vs:=Instantiate.after (state p) m vs.
  Definition initialized p m vs:=Instantiate.bounds (state p) m vs=true.
  Definition tab p m vs:=Materialize.select (Build_limits 0 None)
    (tabs p++HostSpace.table_sizes m) (inst_tab (instance p m vs)).
  Definition mem p m vs:=Materialize.select (Build_limits 0 (Some 0))
    (mems p++mod_mems m) (inst_memory (instance p m vs)).
  Theorem fresh p m vs:instance p m vs=Allocation.fresh (state p) m vs.
  Proof.
    unfold instance,Allocation.fresh. cbn [state s_funcs s_tables s_mems s_globals].
    now rewrite !map_length.
  Qed.
  Lemma selected {A B} (f:A->B) d xs js:
    Materialize.select (f d) (map f xs) js=f (Materialize.select d xs js).
  Proof. destruct js;[reflexivity|apply map_nth]. Qed.
  Lemma tables p m vs:
    s_tables (initial p m vs)=map table (tabs p++HostSpace.table_sizes m).
  Proof.
    cbn [initial Instantiate.before Allocation.extend state s_tables].
    rewrite map_app. unfold HostSpace.table_sizes. rewrite !map_map. reflexivity.
  Qed.
  Lemma memories p m vs:s_mems (initial p m vs)=map mem_mk (mems p++mod_mems m).
  Proof. rewrite map_app. reflexivity. Qed.
  Definition shape p m vs is:=StoreShape.shape (initial p m vs)
    (instance p m vs) (Deploy.context m is).
  Lemma valid p xs b is es vs:
    Mvp.typing (Binary.ast b) is es ->
    Forall2 (external_typing EchoHost.hf (state p)) vs is ->
    Deploy.fits true (state p) xs b is vs -> shape p (Binary.ast b) vs is.
  Proof.
    intros T R K. unfold shape. rewrite fresh.
    pose proof (proj1 (Deploy.specification _ _ _ (proj1 T))) as Q.
    apply (StoreShape.created _ _ _ _ _ _ _ T R (Deploy.objects_ok _ _ _ _ _ _ K) Q).
    exact (proj1 (Initializer.initialized EchoHost.service [] _ _ _ _ _ T R)).
  Qed.
  Lemma lengths p m vs is es:Mvp.typing m is es -> shape p m vs is ->
    SparseSegments.single (inst_tab (instance p m vs)) /\
    SparseSegments.single (inst_memory (instance p m vs)).
  Proof.
    intros [_ [_ [T [M _]]]] K.
    unfold SparseSegments.single.
    rewrite (Forall2_length (StoreShape.tables _ _ _ K)),(Forall2_length (StoreShape.memories _ _ _ K)).
    exact (conj T M).
  Qed.
  Lemma vector p m vs:
    SparseSegments.vector (instance p m vs) (initial p m vs)=table (tab p m vs).
  Proof.
    unfold SparseSegments.vector,Materialize.dispatch,tab. rewrite tables.
    exact (selected table (Build_limits 0 None) _ _).
  Qed.
  Lemma heap p m vs:
    SparseSegments.heap (instance p m vs) (initial p m vs)=mem_mk (mem p m vs).
  Proof.
    unfold SparseSegments.heap,Materialize.linear,mem. rewrite memories. apply selected.
  Qed.
  Lemma one {A B} (xs ys:list A) js (ts:list B) (P:A->B->Prop) R d:
    Forall2 (Catalog.entry xs P) js ts -> PatchList.follow R xs ys -> R d d ->
    R (Materialize.select d xs js) (Materialize.select d ys js).
  Proof.
    intros H F D. inversion H as [|j t ks us [a [J _]]];subst;[exact D|].
    destruct (F j a J) as [b [K T]]. now rewrite (Materialize.selected _ _ _ _ _ J),
      (Materialize.selected _ _ _ _ _ K).
  Qed.
  Theorem preserve p m vs:initialized p m vs ->
    Segments.kept (instance p m vs) (initial p m vs) (final p m vs).
  Proof. intro B. rewrite fresh. exact (Segments.applied _ _ _ B). Qed.
  Lemma count p m vs is:shape p m vs is -> initialized p m vs ->
    Declarations.len (table_data (SparseSegments.vector (instance p m vs) (final p m vs)))=
      lim_min (tab p m vs).
  Proof.
    intros Q B. pose proof (Segments.tables_stay _ _ _ (preserve _ _ _ B)) as K.
    assert (X:Segments.table (instance p m vs)
      (SparseSegments.vector (instance p m vs) (initial p m vs))
      (SparseSegments.vector (instance p m vs) (final p m vs))).
    { apply (one _ _ _ _ _ _ _ (StoreShape.tables _ _ _ Q) K). repeat split;auto. }
    rewrite vector in X. unfold Declarations.len. rewrite (proj1 X). apply slots.
  Qed.
  Definition pages p m vs:=lim_min (mem p m vs).
  Definition maximum p m vs:=match lim_max (mem p m vs) with
    | None=>65536|Some x=>x end.
  Theorem amount p m vs is:shape p m vs is -> initialized p m vs ->
    let r:=SparseSegments.heap (instance p m vs) (final p m vs) in
    65536*pages p m vs=Declarations.len (SparseSegments.memory r) /\
    mem_size r=pages p m vs /\ Linear.limit r=maximum p m vs.
  Proof.
    intros Q B r. pose proof (Segments.memories_stay _ _ _ (preserve _ _ _ B)) as K.
    assert (X:Segments.memory_ok (SparseSegments.heap (instance p m vs) (initial p m vs)) r).
    { apply (one _ _ _ _ _ _ _ (StoreShape.memories _ _ _ Q) K). now repeat split. }
    rewrite heap in X. destruct (Segments.preserve _ _ X) as [L [A _]]. rewrite L,A,memory_size.
    split;[|now split]. unfold Declarations.len,SparseSegments.memory. rewrite map_length.
    eapply eq_trans;[|exact (eq_sym (f_equal N.of_nat (proj1 X)))].
    change (65536*pages p m vs=memory_list.mem_length (mem_data (mem_mk (mem p m vs)))).
    rewrite memory_length. apply N.mul_comm.
  Qed.
  Definition tab_patch p m vs f:=SparseSegments.tab_patch (instance p m vs) f
    IndexRam.blank (Initializer.elements (globs p) vs m) (mod_elem m).
  Definition mem_patch p m vs:=SparseSegments.mem_patch IndexRam.blank
    (Initializer.data (globs p) vs m) (mod_data m).
  Theorem prepare p m vs is es f:
    Mvp.typing m is es -> shape p m vs is -> initialized p m vs ->
    let i:=instance p m vs in let v:=final p m vs in
    SparseBank.holds (tab_patch p m vs f) (f None)
      (map f (table_data (SparseSegments.vector i v))) /\
    SparseBank.holds (mem_patch p m vs) 0 (SparseSegments.memory (SparseSegments.heap i v)).
  Proof.
    intros X Y Q i v. destruct (lengths _ _ _ _ _ X Y) as [F G].
    unfold initialized,Instantiate.bounds in Q. rewrite <-fresh in Q.
    apply andb_true_iff in Q as [T M].
    assert (A:SparseBank.holds IndexRam.blank (f None)
        (map f (table_data (SparseSegments.vector i (initial p m vs))))).
    { unfold i. rewrite vector. cbn [table table_data]. rewrite map_repeat. apply SparseBank.uniform. }
    assert (B:SparseBank.holds IndexRam.blank 0
        (SparseSegments.memory (SparseSegments.heap i (initial p m vs)))).
    { unfold i. rewrite heap.
      change (SparseBank.holds IndexRam.blank 0 (map Linear.octet
        (repeat Byte.zero (N.to_nat (page_size*lim_min (mem p m vs)))))).
      rewrite map_repeat. apply SparseBank.uniform. }
    pose proof (Segments.init_table _ _ _ _ T) as U.
    apply Segments.tables in T. apply Segments.memories in M.
    destruct (SparseSegments.initialize_table _ _ _ f F _ _ T A) as [L H].
    fold i in H.
    destruct (SparseSegments.initialize_data i (Initializer.data (globs p) vs m) (mod_data m) G _
        IndexRam.blank (@Forall2_impl _ _ _ _ (fun n d=>SparseSegments.memory_fits i _ _ n d U) _ _ M)
        ltac:(exact (eq_ind_r (fun r=>SparseBank.holds IndexRam.blank 0 (SparseSegments.memory r)) B H)))
      as [D W].
    unfold v,final,Instantiate.after. rewrite <-fresh. split;[|exact D].
    exact (eq_ind_r (fun t=>SparseBank.holds (tab_patch p m vs f) (f None)
      (map f (table_data t))) L W).
  Qed.
End HostPatch.
