(* SPDX-License-Identifier: Apache-2.0 *)
(* Batched, append-only store allocation. The same instance is tied
   into every native closure, including mutually recursive ones. *)
From WAFER Require Export Catalog.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
Module Allocation.
  Definition table t := let l:=tt_limits t in
    Build_tableinst (repeat None (N.to_nat (lim_min l))) (lim_max l).
  Definition glob (p:module_glob*value) :=
    Build_global (tg_mut (modglob_type (fst p))) (snd p).
  Definition export i e :=
    Build_module_export (modexp_name e) (export_get_v_ext i (modexp_desc e)).
  Section Bulk.
    Context {hf:eqtype.Equality.type}.
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Lemma batch {A B C} (inject:list B->store) (f:A->B) (wrap:nat->C)
      (one:store->A->store*C) old xs :
      (forall ys x, one (inject ys) x=(inject (ys++[f x]),wrap (length ys))) ->
      @alloc_Xs hf _ _ one (inject old) xs=
        (inject (old++map f xs),map wrap (List.seq (length old) (length xs))).
    Proof.
      intros H. unfold alloc_Xs.
      set (step:=fun '(s,ys) (x:A)=>let '(u,y):=one s x in (u,y::ys)).
      assert (aux:forall ys zs,
         fold_left step xs (inject ys,zs)=
         (inject (ys++map f xs),rev (map wrap (List.seq (length ys) (length xs)))++zs)).
      { induction xs as [|x xs IH];intros ys zs.
        - cbn [map fold_left length List.seq rev app]. now rewrite app_nil_r.
        - cbn [fold_left step]. rewrite H,IH,app_length.
          cbn [map length List.seq rev]. rewrite Nat.add_1_r,<-!app_assoc. reflexivity. }
      rewrite aux,app_nil_r,rev_involutive. reflexivity.
    Qed.
  End Bulk.
  Section Heap.
    Context {hf:eqtype.Equality.type}.
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Definition native (i:instance) (f:module_func) : function_closure (eqtype.Equality.sort hf) :=
      let '(Mk_typeidx k):=modfunc_type f in
      FC_func_native i (nth k (inst_types i) (Tf [] [])) (modfunc_locals f) (modfunc_body f).
    Definition fresh (st:store) m vs :=
      Build_instance (mod_types m)
        (Catalog.functions vs ++ List.seq (length (s_funcs st)) (length (mod_funcs m)))
        (Catalog.tables vs ++ List.seq (length (s_tables st)) (length (mod_tables m)))
        (Catalog.memories vs ++ List.seq (length (s_mems st)) (length (mod_mems m)))
        (Catalog.globals vs ++ List.seq (length (s_globals st)) (length (mod_globals m))).
    Definition extend (st:store) m i gvs :=
      Build_store_record
        (s_funcs st ++ map (native i) (mod_funcs m))
        (s_tables st ++ map table (map modtab_type (mod_tables m)))
        (s_mems st ++ map mem_mk (mod_mems m))
        (s_globals st ++ map glob (combine (mod_globals m) gvs)).
    Lemma functions (s:store) fs i : alloc_funcs hf s fs i =
      (Build_store_record (s_funcs s++map (native i) fs) (s_tables s) (s_mems s) (s_globals s),
       map Mk_funcidx (List.seq (length (s_funcs s)) (length fs))).
    Proof.
      destruct s as [f t m g]. unfold alloc_funcs;cbn [s_funcs s_tables s_mems s_globals].
      apply (batch (fun r=>Build_store_record r t m g) (native i) Mk_funcidx).
      intros ys [[n] ls es]. reflexivity.
    Qed.
    Lemma tables (s:store) ts : alloc_tabs hf s ts =
      (Build_store_record (s_funcs s) (s_tables s++map table ts) (s_mems s) (s_globals s),
       map Mk_tableidx (List.seq (length (s_tables s)) (length ts))).
    Proof.
      destruct s as [f t m g]. unfold alloc_tabs;cbn [s_funcs s_tables s_mems s_globals].
      apply (batch (fun r=>Build_store_record f r m g) table Mk_tableidx).
      intros ys [[x y] et]. unfold alloc_tab. rewrite MemoryStep.nat_pages. reflexivity.
    Qed.
    Lemma memories (s:store) ms : alloc_mems hf s ms =
      (Build_store_record (s_funcs s) (s_tables s) (s_mems s++map mem_mk ms) (s_globals s),
       map Mk_memidx (List.seq (length (s_mems s)) (length ms))).
    Proof.
      destruct s as [f t m g]. unfold alloc_mems;cbn [s_funcs s_tables s_mems s_globals].
      apply (batch (fun r=>Build_store_record f t r g) mem_mk Mk_memidx).
      intros ys [x y]. reflexivity.
    Qed.
    Lemma globals (s:store) gs vs : alloc_globs hf s gs vs =
      (Build_store_record (s_funcs s) (s_tables s) (s_mems s) (s_globals s++map glob (combine gs vs)),
       map Mk_globalidx (List.seq (length (s_globals s)) (length (combine gs vs)))).
    Proof.
      destruct s as [f t m g]. unfold alloc_globs;cbn [s_funcs s_tables s_mems s_globals].
      apply (batch (fun r=>Build_store_record f t m r) glob Mk_globalidx).
      intros ys [x y]. reflexivity.
    Qed.
    Theorem allocated (st:store) m vs gvs :
      length (mod_globals m)=length gvs ->
      let i:=fresh st m vs in
      alloc_module hf st m vs gvs (extend st m i gvs,i,map (export i) (mod_exports m))=true.
    Proof.
      intros H i. unfold alloc_module,extend. rewrite functions,tables,memories,globals.
      cbn [s_funcs s_tables s_mems s_globals]. rewrite map_length,combine_length,<-H,Nat.min_id.
      rewrite !map_app,!map_map. cbn beta iota. rewrite !map_id.
      repeat rewrite andb_true_iff. repeat split; apply Catalog.same_type; reflexivity.
    Qed.
  End Heap.
  Lemma earlier {A} (ys:list A) xs k x :
    nth_error xs k=Some x -> nth_error (xs++ys) k=Some x.
  Proof.
    intro E. rewrite nth_error_app1; [assumption|apply nth_error_Some;congruence].
  Qed.
  Lemma later {A} (xs:list A) ys k :
    nth_error (xs++ys) (length xs+k)=nth_error ys k.
  Proof. rewrite nth_error_app2 by lia. f_equal;lia. Qed.
  Lemma preserve {A B} (xs ys:list A) (P:A->B->Prop) as0 bs :
    Forall2 (Catalog.entry xs P) as0 bs ->
    Forall2 (Catalog.entry (xs++ys) P) as0 bs.
  Proof.
    intro T. eapply Forall2_impl;[|exact T].
    intros i t [y [H U]]. exists y. split;[now apply earlier|assumption].
  Qed.
  Lemma addresses {A B} (xs ys:list A) (P:A->B->Prop) ts :
    Forall2 P ys ts -> Forall2 (Catalog.entry (xs++ys) P) (List.seq (length xs) (length ys)) ts.
  Proof.
    intro T. revert xs. induction T as [|y t ys ts U T IH];intro xs;[constructor|].
    cbn [length List.seq]. constructor.
    - exists y. split;[|exact U]. rewrite nth_error_app2,Nat.sub_diag;auto.
    - specialize (IH (xs++[y])). rewrite <-app_assoc,app_length,Nat.add_1_r in IH. exact IH.
  Qed.
  Lemma paired {A B C} (f:A->C) (P:A->B->Prop) (Q:C->B->Prop) xs ys :
    (forall x y, P x y -> Q (f x) y) -> Forall2 P xs ys -> Forall2 Q (map f xs) ys.
  Proof. intros H T;induction T;constructor;auto. Qed.
  Lemma enumerate {A B} (f:A->B) (Q:B->A->Prop) xs :
    (forall x,In x xs -> Q (f x) x) -> Forall2 Q (map f xs) xs.
  Proof.
    induction xs as [|x xs IH];intro H;[constructor|].
    constructor; [apply H;now left|apply IH;intros;apply H;now right].
  Qed.
  Lemma both {A B C} (P:A->B->Prop) (f:A->C) (xs:list A) ys n x y :
    Forall2 P xs ys -> nth_error xs n=Some x -> nth_error ys n=Some y ->
    nth_error (map f xs) n=Some (f x) /\ P x y.
  Proof.
    intros H E T. split;[now rewrite nth_error_map,E|].
    destruct (Catalog.left _ _ _ _ _ H E) as [z [J R]];congruence.
  Qed.
End Allocation.
