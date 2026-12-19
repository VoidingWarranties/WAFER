(* SPDX-License-Identifier: Apache-2.0 *)
(* Discharge the host assumptions and decide all on-chip image bounds
   for modules with no imports. No requirement on the external heap. *)
From Sable Require Export Exports BinaryCases.
From Wasm Require Import interpreter_func.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module ClosedSource.
  Local Open Scope N_scope.
  Module D:=Declarations.
  Module E:=interpreter_func.EmptyHost.
  Module U:=Deploy.
  Module B0:=Binary.
  Module A:=Allocation.
  Module X:=Exports.
  Definition prepare := @Install.run E.host_function_eqType empty_store_record [] 32767.
  Definition fits (rom:list N) b :=
    let m:=B0.ast b in
    (D.len rom <? 2^32) && (D.len (mod_types m) <? 2^32) &&
    (D.len (mod_funcs m) <=? Records.null) &&
    seq.all (fun t => D.len (Descriptors.params t) <? 65536) (U.types m).
  Lemma within {hf:eqtype.Equality.type} (s:store_record (eqtype.Equality.sort hf)) rom b :
    Mvp.space 32767 b -> fits rom b=true -> U.fits false s rom b [] [].
  Proof.
    intros L F. unfold fits in F. rewrite !andb_true_iff,!N.ltb_lt,N.leb_le in F.
    destruct F as [[[B T] M] V]. constructor.
    - exact B.
    - constructor.
      + exact T.
      + cbn [Allocation.fresh inst_funcs Catalog.functions ext_funcs seq.pmap map app].
        unfold D.len. now rewrite seq_length.
      + cbn [ext_t_funcs seq.pmap app]. apply (proj1 (Mvp.every _ _ _
          (fun t=>N.ltb_lt (D.len (Descriptors.params t)) 65536))). exact V.
      + exact L.
    - constructor;intros k y [].
    - apply Materialize.distinct. apply seq_NoDup.
    - apply Descriptors.no_services.
  Qed.
  Definition examine rom :=
    match Mvp.examine 32767 rom with
    | Mvp.Valid b [] es=>if fits rom b then Some (b,es) else None
    | _=>None end.
  Lemma examined rom b es : examine rom=Some (b,es) ->
    B0.source rom b /\ Mvp.space 32767 b /\
    Mvp.typing (B0.ast b) [] es /\ U.fits false empty_store_record rom b [] [].
  Proof.
    unfold examine. destruct (Mvp.examine _ _) as [| | |b' [|t ts] ts'] eqn:H;try discriminate.
    destruct (fits _ _) eqn:F;[|discriminate].
    intro L;inversion L;subst. apply Mvp.decides in H.
    destruct H as [S [Q U0]]. split;[exact S|]. split;[exact Q|]. split;[exact U0|].
    now apply within.
  Qed.
  Lemma link m es : module_typing m [] es ->
    Catalog.linked empty_store_record [] m [] [].
  Proof.
    intro H. destruct (Initializer.contexts _ _ _ H) as [ts [_ [_ [_ [_ [_ [I _]]]]]]].
    destruct (mod_imports m) eqn:E in I;[|inversion I]. split;[rewrite E|];constructor.
  Qed.
  Lemma success rom b es z :
    examine rom=Some (b,es) ->
    instantiate E.host_function_eqType E.host_instance empty_store_record (B0.ast b) [] z ->
    prepare rom=Install.Success b [] es [] z.
  Proof.
    intros L V. destruct (examined _ _ _ L) as [S [C [T U0]]].
    apply (Install.exact E.host_instance tt). split;[exact (conj S (conj C T))|].
    split;[exact (link _ _ (proj1 T))|assumption].
  Qed.
  Definition at_name key k j ps r (m:module) es :=
    match mod_start m,nth_error (mod_exports m) k,nth_error es k with
    | None,Some (Build_module_export name0 (MED_func (Mk_funcidx n))),Some (ET_func tf)=>
      if Mvp.names_equal key name0 then
       Nat.eqb n j && eqtype.eq_op tf (Tf ps (sigs r)) else false
    | _,_,_=>false end.
  Lemma first key k j args r m es : at_name key k j (map typeof args) r m es=true ->
    X.first m es (Some key) j args r.
  Proof.
    unfold at_name. destruct (mod_start m) eqn:S;[discriminate|].
    destruct (nth_error (mod_exports m) k) as [[n [[a]| | |]]|] eqn:J;try discriminate.
    destruct (nth_error es k) as [[t| | |]|] eqn:V;try discriminate.
    destruct (Mvp.names_equal key n) as [E|];[|discriminate].
    rewrite andb_true_iff,Nat.eqb_eq,Catalog.same_type. intros [L H]. subst.
    split;[assumption|]. exists k;auto.
  Qed.
  Definition usable rom key k j ps r :=
    match examine rom with
    | Some (b,es)=>at_name key k j ps r (B0.ast b) es
    | None=>false end.
  Lemma extract rom key k j ps r b : usable rom key k j ps r=true -> B0.source rom b ->
    exists es, examine rom=Some (b,es) /\ at_name key k j ps r (B0.ast b) es=true.
  Proof.
    unfold usable. destruct (examine rom) as [[b' es]|] eqn:E; [|discriminate].
    intros T H. destruct (examined _ _ _ E) as [S _].
    apply B0.exact in H,S. assert (b'=b) by congruence. subst. eauto.
  Qed.
  Definition program rom b u j args:=U.installed empty_store_record rom b [] [] u j args.
  Definition ready rom b u j args r :=
    let p:=program rom b u j args in
    @Initial.ready E.host_function_eqType false p u (image p) args (U.target empty_store_record b [] j) r.
  Theorem load rom key k j args r b u i xs start :
    usable rom key k j (map typeof args) r=true -> B0.source rom b ->
    instantiate E.host_function_eqType E.host_instance empty_store_record (B0.ast b) [] (u,i,xs,start) ->
    ready rom b u j args r.
  Proof.
    intros Y B V. destruct (extract _ _ _ _ _ _ _ Y B) as [es [E T]].
    destruct (examined _ _ _ E) as [_ [_ [_ F]]].
    exact (proj2 (X.ready E.host_instance tt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (success _ _ _ _ E V) F (first _ _ _ args _ _ _ T) (Nat.le_0_l j))).
  Qed.
  Definition admitted rom key k j ps r :=
    match examine rom with
    | Some (b,es)=>at_name key k j ps r (B0.ast b) es &&
        Instantiate.bounds empty_store_record (B0.ast b) []
    | None=>false end.
  Definition invocation rom j args r :=
    exists b u i xs,B0.source rom b /\
      instantiate E.host_function_eqType E.host_instance empty_store_record (B0.ast b) [] (u,i,xs,None) /\
      ready rom b u j args r.
  Theorem bootable rom key k j args r :
    admitted rom key k j (map typeof args) r=true -> invocation rom j args r.
  Proof.
    unfold admitted. destruct (examine rom) as [[b es]|] eqn:E; [|discriminate].
    rewrite andb_true_iff. intros [T X0].
    destruct (examined _ _ _ E) as [B [_ [U0 _]]].
    pose proof (Instantiate.approved E.host_instance tt _ _ _ _ _ U0
      (proj2 (link _ _ (proj1 U0))) X0) as V.
    destruct (first key k j args r _ _ T) as [S _].
    unfold Instantiate.built,Instantiate.start in V. rewrite S in V.
    exists b. eexists _,_,_. split;[exact B|]. split;[exact V|].
    eapply load;[unfold usable;rewrite E;exact T|exact B|exact V].
  Qed.
End ClosedSource.
