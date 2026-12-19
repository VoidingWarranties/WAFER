(* SPDX-License-Identifier: Apache-2.0 *)
(* Materialize a canonical image of one instance. A global slot holds
   the current value. A table slot holds a callable index and signature
   ID. Original byte offsets and Wasm store addresses remain distinct. *)
From Sable Require Export StoreShape.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module Materialize.
  Local Open Scope N_scope.
  Module S0:=StoreShape.
  Module D:=Declarations.
  Module K:=TypeKeys.
  Module R:=Rows.
  Module C:=Catalog.
  Definition select {A} (d:A) (xs:list A) (js:list nat) :=
    match js with []=>d|j::_=>nth j xs d end.
  Lemma selected {A} (d:A) xs j js y :
    nth_error xs j=Some y -> select d xs (j::js)=y.
  Proof. apply nth_error_nth. Qed.
  Lemma head {A B} (xs:list A) js (b:B) bs P d :
    Forall2 (C.entry xs P) js (b::bs) ->
    exists j tail, js=j::tail /\ nth_error xs j=Some (select d xs js) /\ P (select d xs js) b.
  Proof.
    intro F. inversion F as [|j y rest ts [a [H U]]];subst.
    exists j,rest. rewrite (selected _ _ _ _ _ H). auto.
  Qed.
  Definition linear (ms:list memory) i :=
    select (mem_mk (Build_limits 0 (Some 0))) ms (inst_memory i).
  Definition dispatch (ts:list tableinst) i := select dummy_table ts (inst_tab i).
  Definition global_slot (gs:list global) (j:datatypes.globaladdr) :=
    match nth_error gs j with Some g=>Linear.raw (g_val g)| None=>0 end.
  Definition writable ts j :=
    match nth_error ts (N.to_nat j) with Some t=>is_mut t|None=>false end.
  Definition mutable ts :=
    filter (writable ts) (map N.of_nat (List.seq 0 (length ts))).
  Lemma access ts j : In j (mutable ts) <-> writable ts j=true.
  Proof.
    unfold mutable. rewrite filter_In. split; [tauto|]. intro H.
    split;[|assumption]. apply in_map_iff. exists (N.to_nat j). split;[apply N2Nat.id|].
    apply in_seq. unfold writable in H. destruct (nth_error ts (N.to_nat j)) eqn:E;
      [|discriminate]. apply Variables.present in E. unfold Variables.indexed in E. lia.
  Qed.
  Section View.
    Context {hf:eqtype.Equality.type}.
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Definition slot (s:store) i (v:funcelem) :=
      match v with
      | None=>Records.pair Records.null 0
      | Some a=>
        let f:=K.rank Nat.eq_dec (inst_funcs i) a in
        let k:=match nth_error (s_funcs s) a with
          | Some cl=>K.tag (inst_types i) (@cl_type hf cl) | None=>0 end in
        Records.pair f k end.
    Definition view (s:store) i idx args desc blocks :=
      let m:=linear (s_mems s) i in let t:=dispatch (s_tables s) i in
      R.Bundle idx (D.len (table_data t)) (mem_size m) (Linear.limit m)
        args (map (global_slot (s_globals s)) (inst_globs i))
        (R.keys (inst_globs i))
        desc (map (K.tag (inst_types i)) (inst_types i))
        (map (slot s i) (table_data t)) blocks (map Linear.octet (ml_data (mem_data m))).
    Definition load (s:store) i c rom idx args desc blocks :=
      Program rom (mutable (tc_global c)) i c (R.pack (view s i idx args desc blocks)).
    Lemma linear_ok (s:store) i c : S0.shape s i c -> R.heap (linear (s_mems s) i).
    Proof.
      intro Q. pose proof (S0.memories _ _ _ Q) as M.
      destruct (tc_memory c) as [|b bs].
      - destruct (inst_memory i) eqn:Z;[|inversion M]. unfold linear. rewrite Z. unfold R.heap.
        change (Byte.zero=Byte.repr 0 /\ 0=0 /\ 0<=0<=65536). split; [reflexivity|lia].
      - destruct (head _ _ _ _ _ (mem_mk (Build_limits 0 (Some 0))) M)
          as [k [ks [_ [_ [X _]]]]]. exact X.
    Qed.
    Lemma table_ok (s:store) i c : S0.shape s i c -> S0.small i (dispatch (s_tables s) i).
    Proof.
      intro Q. pose proof (S0.tables _ _ _ Q) as T.
      destruct (tc_table c) as [|b bs].
      - destruct (inst_tab i) eqn:Z;[|inversion T]. unfold dispatch. rewrite Z. split;[reflexivity|constructor].
      - destruct (head _ _ _ _ _ dummy_table T) as [k [ks [_ [_ [X _]]]]]. exact X.
    Qed.
    Lemma header (s:store) i c idx args desc blocks :
      S0.shape s i c -> idx<2^32 ->
      let b:=view s i idx args desc blocks in
      Launch.header (R.pack b) idx (R.count b) (R.current b) (R.maximum b).
    Proof.
      intros Q H b. destruct (linear_ok _ _ _ Q) as [_ [_ [L U]]].
      apply R.begin_at;[exact H|exact (proj1 (table_ok _ _ _ Q))|exact L|exact U].
    Qed.
    Lemma objects (s:store) i c rom idx args desc blocks :
      S0.shape s i c ->
      let p:=load s i c rom idx args desc blocks in World.objects p s (image p).
    Proof.
      intros Q p. pose proof (S0.globs _ _ _ Q) as G.
      constructor.
      - intros r j _;reflexivity.
      - split;[apply R.route;reflexivity|].
        intros j k K0. change (nth_error (inst_globs i) j=Some k) in K0.
        destruct (C.left _ _ _ _ _ G K0) as [t [_ [g [H _]]]].
        exists g. split;[exact H|]. cbn [p load image].
        rewrite (R.first (view s i idx args desc blocks) (inst_globs i) _ _ eq_refl K0).
        pose proof (K.hit Nat.eq_dec _ _ (nth_error_In _ _ K0)) as L.
        set (a:=K.rank Nat.eq_dec (inst_globs i) k) in L |- *.
        rewrite <-(N2Nat.id a). apply R.glob.
        cbn [view R.globals]. rewrite nth_error_map.
        change (option_map (global_slot (s_globals s)) (@nth_error nat (inst_globs i) (N.to_nat a))=Some (Linear.raw (g_val g))). rewrite L. cbn [option_map]. unfold global_slot. now rewrite H.
      - intros j t J. destruct (C.right _ _ _ _ _ G J) as [k [K0 [g [H [A B0]]]]].
        exists k,g. split;[exact K0|]. split;[exact H|]. split;[exact A|]. split;[exact B0|].
        intro M. apply access.
        unfold writable. cbn [p load declarations] in J. rewrite Nat2N.id,J. exact M.
      - intro N0. pose proof (S0.memories _ _ _ Q) as M.
        change (tc_memory c<>[]) in N0. destruct (tc_memory c) as [|b bs];[contradiction|].
        destruct (head _ _ _ _ _ (mem_mk (Build_limits 0 (Some 0))) M) as [k [ks [E [H [X _]]]]].
        exists k,ks,(linear (s_mems s) i). split;[exact E|]. split;[exact H|].
        apply R.memory;[exact X|reflexivity..].
    Qed.
    Lemma signature_ids (s:store) i idx args desc blocks :
      D.len (inst_types i)<2^32 ->
      Signatures.types (R.pack (view s i idx args desc blocks)) (K.dictionary (inst_types i)) i.
    Proof.
      intros H j t J. exists (K.tag (inst_types i) t). split.
      - now apply K.found;[assumption|apply nth_error_In in J].
      - apply R.signature. cbn [R.signatures view]. rewrite nth_error_map,J. reflexivity.
    Qed.
    Definition signatures i c := incl (tc_func_t c) (inst_types i).
    Lemma slots (s:store) i c idx args desc blocks :
      S0.shape s i c -> idx<2^32 -> D.len (inst_types i)<2^32 ->
      D.len (inst_funcs i)<=Records.null -> signatures i c ->
      tc_table c<>[] ->
      let b:=view s i idx args desc blocks in
      @Signatures.table hf s (Build_frame [] i) (R.pack b)
        (K.dictionary (inst_types i)) (dispatch (s_tables s) i).
    Proof.
      intros Q L Y Z H T b. pose proof (table_ok _ _ _ Q) as [S U].
      constructor.
      - pose proof (S0.tables _ _ _ Q) as K0.
        destruct (tc_table c) as [|ty ts]; [contradiction|].
        destruct (head _ _ _ _ _ dummy_table K0) as [k [ks [E [G _]]]].
        exists k,ks. now split.
      - intros j v J. assert (O:Snapshot.get (R.pack b) 8 (N.of_nat j)=Some (slot s i v)).
        { apply R.element. cbn [b view R.table]. now rewrite nth_error_map,J. }
        destruct v as [a|];[|exists 0;split;[reflexivity|exact O]].
        pose proof (proj1 (Forall_forall _ _) U _ (nth_error_In _ _ J)) as I.
        change (In a (inst_funcs i)) in I.
        pose proof (K.hit Nat.eq_dec _ _ I) as E.
        destruct (C.left _ _ _ _ _ (S0.funcs _ _ _ Q) E) as [ty [D0 [cl [F G]]]].
        unfold C.func in G. exists (K.rank Nat.eq_dec (inst_funcs i) a), (K.tag (inst_types i) ty),cl.
        split;[exact (N.lt_le_trans _ _ _ (K.range Nat.eq_dec _ _ I) Z)|].
        split;[exact E|]. split;[exact F|]. split.
        + rewrite G. apply K.found;[assumption|apply H;now apply nth_error_In in D0].
        + cbn [slot] in O. rewrite F,G in O. exact O.
      - exists idx. split;[exact L|]. split;[exact S|reflexivity].
    Qed.
    Definition scalar i := Forall (fun t=>(length (Mvp.codomain t)<=1)%nat) (inst_types i).
    Lemma single i ps rs : scalar i -> In (Tf ps rs) (inst_types i) ->
      exists r,rs=sigs r.
    Proof.
      intros H I. pose proof (proj1 (Forall_forall _ _) H _ I) as L.
      destruct rs as [|x [|y xs]].
      - exists None. reflexivity.
      - exists (Some x). reflexivity.
      - cbn [Mvp.codomain length] in L. lia.
    Qed.
    Theorem linked (s:store) i c rom idx args desc blocks :
      S0.shape s i c -> idx<2^32 -> D.len (inst_types i)<2^32 ->
      D.len (inst_funcs i)<=Records.null -> signatures i c -> scalar i ->
      @Links.linked hf (load s i c rom idx args desc blocks) s.
    Proof.
      intros Q L Y Z H G. constructor.
      - intros j ps rs J. destruct (C.right _ _ _ _ _ (S0.funcs _ _ _ Q) J)
          as [k [E [f [F T]]]].
        destruct (single i ps rs G (H _ (nth_error_In _ _ J))) as [r R0].
        exists k,f,r. split;[exact E|]. split;[exact F|]. now split.
      - intros j ps rs J. change (nth_error (tc_types_t c) j=Some (Tf ps rs)) in J.
        rewrite <- (S0.types _ _ _ Q) in J. split;[exact J|].
        exact (single _ _ _ G (nth_error_In _ _ J)).
      - intro T. exists (K.dictionary (inst_types i)),(dispatch (s_tables s) i).
        split;[apply K.unique|]. split;[now apply signature_ids|].
        exact (slots s i c idx args desc blocks Q L Y Z H T).
    Qed.
  End View.
End Materialize.
