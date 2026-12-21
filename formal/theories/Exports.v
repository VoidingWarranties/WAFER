(* SPDX-License-Identifier: Apache-2.0 *)
(* Export names remain byte strings. A native entry can be selected
   by its original start declaration or by a published name. *)
From WAFER Require Export Deploy.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module Exports.
  Module U:=Deploy.
  Definition func j:=MED_func (Mk_funcidx j).
  Definition starts j:=Build_module_start (Mk_funcidx j).
  Fixpoint lookup name0 xs :=
    match xs with
    | []=>None
    | e::ys=>if Mvp.names_equal name0 (modexp_name e)
             then Some (modexp_desc e) else lookup name0 ys
    end.
  Lemma found name0 xs d : lookup name0 xs=Some d ->
    In (Build_module_export name0 d) xs.
  Proof.
    induction xs as [|[u v] xs IH];[discriminate|].
    cbn [lookup modexp_name modexp_desc]. destruct (Mvp.names_equal name0 u).
    - intro E. inversion E;subst. now left.
    - intro E. right;auto.
  Qed.
  Lemma unique name0 xs d : NoDup (map modexp_name xs) ->
    In (Build_module_export name0 d) xs -> lookup name0 xs=Some d.
  Proof.
    induction xs as [|[u v] xs IH];[intros _ []|].
    cbn [map]. rewrite NoDup_cons_iff. cbn [lookup modexp_name modexp_desc].
    intros [A B0] [H|H].
    - inversion H;subst. destruct (Mvp.names_equal _ _);congruence.
    - destruct (Mvp.names_equal name0 u) as [->|];[|now apply IH].
      exfalso. apply A. exact (in_map modexp_name xs (Build_module_export u d) H).
  Qed.
  Lemma publish i name0 xs :
    lookup name0 (map (Allocation.export i) xs)=
      option_map (export_get_v_ext i) (lookup name0 xs).
  Proof.
    induction xs as [|e xs IH];[reflexivity|].
    cbn [lookup map Allocation.export modexp_name modexp_desc].
    destruct (Mvp.names_equal _ _);[reflexivity|exact IH].
  Qed.
  Lemma startup m is es j :
    module_typing m is es -> mod_start m=Some (starts j) -> U.native is j ->
    U.entry m is j [] None.
  Proof.
    intros H J N. split;[exact N|].
    destruct (U.specification _ _ _ H) as [_ [_ [K _]]]. rewrite J in K.
    cbn [pred_option module_start_typing starts modstart_func] in K.
    apply andb_true_iff in K as [_ L]. destruct (nth_error _ _) eqn:X in L;[|discriminate].
    apply Catalog.same_type in L. subst. exact X.
  Qed.
  Definition exposed m es name0 j args r :=
    exists k,nth_error (mod_exports m) k=Some (Build_module_export name0 (func j)) /\
      nth_error es k=Some (ET_func (Tf (map typeof args) (sigs r))).
  Lemma invoke m is es name0 j args r : Mvp.typing m is es ->
    exposed m es name0 j args r -> U.native is j ->
    U.entry m is j args r /\ lookup name0 (mod_exports m)=Some (func j).
  Proof.
    intros [H [_ [_ [_ [_ [_ [X _]]]]]]] [k [J L]] N.
    split; [split;[exact N|]|exact (unique _ _ _ X (nth_error_In _ _ J))].
    destruct (U.specification _ _ _ H) as [_ [_ [_ K]]].
    destruct (Catalog.left _ _ _ _ _ K J) as [t [E V]].
    rewrite L in E. inversion E;subst t.
    cbn [modexp_desc func module_export_typing] in V.
    apply andb_true_iff in V as [_ G]. destruct (nth_error _ _) eqn:Y in G;[|discriminate].
    apply Catalog.same_type in G. congruence.
  Qed.
  Definition first m es (key:option name) j args r :=
    match key with
    | None=>mod_start m=Some (starts j) /\ args=[] /\ r=None
    | Some k=>mod_start m=None /\ exposed m es k j args r end.
  Definition bound key addr exps start :=
    match key with
    | None=>start=Some addr
    | Some k=>start=None /\ lookup k exps=Some (func addr)
    end.
  Section Store.
    Context {hf:eqtype.Equality.type} (h:host hf) (hs:eqtype.Equality.sort (host_state h)).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Theorem ready imports (s:store) d cap rom b is es vs u i exps start key j args r :
      Install.run s d cap rom=Install.Success b is es vs (u,i,exps,start) ->
      U.fits imports s rom b is vs -> first (Binary.ast b) es key j args r -> U.native is j ->
      let p:=U.installed s rom b is vs u j args in let addr:=U.target s b vs j in
      bound key addr exps start /\ @Initial.ready hf imports p u (image p) args addr r.
    Proof.
      intros E K X N p addr.
      destruct (U.prepare h hs _ _ _ _ _ _ _ _ _ _ _ _ _ E K)
        as [_ [T [_ [_ [A [_ [B [V Y]]]]]]]].
      subst i exps start.
      destruct key as [k|];destruct X as [W Q].
      - destruct (invoke _ _ _ _ _ _ _ T Q N) as [L Z0].
        split;[|exact (proj2 (Y _ _ _ L))].
        unfold bound,Instantiate.start. rewrite W,publish,Z0. now split.
      - destruct Q as [-> ->].
        destruct (Y _ _ _ (startup _ _ _ _ (proj1 T) W N)) as [J R].
        split;[|exact R]. unfold bound,Instantiate.start. rewrite W. exact J.
    Qed.
  End Store.
End Exports.
