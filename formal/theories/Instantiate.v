(* SPDX-License-Identifier: Apache-2.0 *)
(* For validated and resolved inputs, compute the unique instantiation
   or prove none exists. Both bounds passes precede both writes. *)
From Sable Require Export Initializer.
From Wasm Require instantiation_properties.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
Module Instantiate.
  Module A:=Allocation.
  Module I:=Initializer.
  Module P:=instantiation_properties.
  Definition start m i := operations.option_bind
    (fun s=>nth_error (inst_funcs i) (let '(Mk_funcidx k):=modstart_func s in k))
    (mod_start m).
  Section Construct.
    Context {hf:eqtype.Equality.type}.
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Definition result := (store * instance * list module_export * option nat)%type.
    Definition before (s:store) m vs :=
      A.extend s m (A.fresh s m vs) (I.inits (s_globals s) vs m).
    Definition bounds (s:store) m vs :=
      let i:=A.fresh s m vs in let u:=before s m vs in
      check_bounds_elem hf i u m (I.elements (s_globals s) vs m) &&
      check_bounds_data hf i u m (I.data (s_globals s) vs m).
    Definition after (s:store) m vs :=
      let i:=A.fresh s m vs in let u:=before s m vs in
      let v:=init_tabs hf u i (map nat_of_int (I.elements (s_globals s) vs m)) (mod_elem m) in
      init_mems hf v i (map N_of_int (I.data (s_globals s) vs m)) (mod_data m).
    Definition built (s:store) m vs : result :=
      let i:=A.fresh s m vs in (after s m vs,i,map (A.export i) (mod_exports m),start m i).
    Definition run (s:store) m vs :=
      if bounds s m vs then Some (built s m vs) else None.
    Variable (h:host hf) (hs:eqtype.Equality.sort (host_state h)).
    Lemma approved (s:store) m vs is es :
      Mvp.typing m is es -> Forall2 (external_typing hf s) vs is ->
      bounds s m vs=true -> instantiate hf h s m vs (built s m vs).
    Proof.
      intros U L B. unfold bounds in B. apply andb_true_iff in B as [X Y].
      destruct (I.initialized h hs s m vs is es U L) as [_ [G [E D]]].
      unfold instantiate,built.
      exists is,es,hs,(before s m vs),(I.inits (s_globals s) vs m),
        (I.elements (s_globals s) vs m),(I.data (s_globals s) vs m).
      split;[exact (proj1 U)|]. split;[exact L|].
      split; [apply A.allocated;unfold I.inits;now rewrite map_length|].
      split;[exact G|]. split;[exact E|]. split;[exact D|].
      split;[exact X|]. split;[exact Y|].
      split; [unfold check_start|]; apply Catalog.same_type; reflexivity.
    Qed.
    Lemma necessary (s:store) m vs is es z :
      Mvp.typing m is es -> Forall2 (external_typing hf s) vs is ->
      instantiate hf h s m vs z -> bounds s m vs=true.
    Proof.
      destruct z as [[[u i] xs] k].
      intros U L (_is&_es&q&w&g&e&d&_&_&A0&G0&E0&D0&X&Y&_).
      destruct (I.initialized h q s m vs is es U L) as [V [G [E D]]].
      pose proof (proj1 U) as T.
      pose proof (@P.Forall2_length _ _ _ _ _ V) as K.
      pose proof (@P.Forall2_length _ _ _ _ _ G0) as K0.
      pose proof (A.allocated s m vs _ K) as A1.
      destruct (@P.alloc_module_det hf h q q s m vs is es g (I.inits (s_globals s) vs m)
        w (before s m vs) i (A.fresh s m vs) xs _ T L (eq_sym K0) (eq_sym K) A0 A1 G0 G)
        as [F [B H]]. inversion F;subst i xs. subst w.
      pose proof (@P.module_elem_init_det hf h _ _ _ _ _ _ _ _ _ T E0 E) as J.
      pose proof (@P.module_data_init_det hf h _ _ _ _ _ _ _ _ _ T D0 D) as Q.
      subst e d. unfold bounds. now apply andb_true_iff.
    Qed.
    Theorem exact (s:store) m vs is es z :
      Mvp.typing m is es -> Forall2 (external_typing hf s) vs is ->
      (run s m vs=Some z <-> instantiate hf h s m vs z).
    Proof.
      intros U L. unfold run. split.
      - destruct (bounds _ _ _) eqn:B; [|discriminate].
        intro H;inversion H;subst. exact (approved s m vs is es U L B).
      - intro H. pose proof (necessary _ _ _ _ _ _ U L H) as B.
        rewrite B. f_equal. apply (@P.instantiate_det hf h s m vs);
          [exact (approved s m vs is es U L B)|exact H].
    Qed.
  End Construct.
End Instantiate.
