(* SPDX-License-Identifier: Apache-2.0 *)
(* Concrete descriptors, arguments and sparse heap for evaluating
   the actual checked boot ROM by reduction on bounded input blobs. *)
From Sable Require Export BootSparse BatchRun Protection.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module BootSeed.
  Local Open Scope N_scope.
  Local Notation E:=ClosedSource.E.host_function_eqType.
  Local Notation store:=ClosedSource.E.store_record.
  Local Opaque mem_mk BootSource.rom BootSource.store BootSource.inst.
  Definition file:=match Binary.decode BootSource.rom with
    | Some b=>b|None=>Binary.File [] [] [] [] [] [] [] None [] [] [] end.
  Theorem verified: exists types,BootSource.checked file types.
  Proof.
    destruct BootSource.verified as [b [ts Q]]. exists ts. unfold file.
    now rewrite (proj2 (Binary.exact _ _) (BootSource.parsed _ _ Q)).
  Qed.
  Definition datum b:=match mod_data (Binary.ast b) with [d]=>moddata_init d|_=>[] end.
  Lemma memory b:BootSource.layout b ->
    s_mems (BootSource.store b)=[BootMemory.initial (datum b)] /\ length (datum b)=137%nat.
  Proof.
    intro Q. destruct (BootMemory.reset _ Q) as [bs [H [L D]]].
    unfold datum. rewrite H. now split.
  Qed.
  Definition tables b:= map Allocation.table (map modtab_type (mod_tables (Binary.ast b))).
  Definition globals b:=let m:=Binary.ast b in
    map Allocation.glob (combine (mod_globals m) (Initializer.inits [] [] m)).
  Definition slots b:= map (Materialize.global_slot (globals b)) (inst_globs (BootSource.inst b)).
  Definition writable b:=Materialize.mutable (tc_global (Deploy.context (Binary.ast b) [])).
  Definition disp b:=Materialize.dispatch (tables b) (BootSource.inst b).
  Local Transparent BootSource.rom BootSource.inst.
  Example static : mod_elem (Binary.ast file)=[] /\ table_data (disp file)=[None] /\
    slots file=[7210288;1168;1049776;1200;2098352] /\ writable file=[0].
  Proof. vm_compute. now repeat split. Qed.
  Local Transparent BootSource.store.
  Lemma objects b : mod_elem (Binary.ast b)=[] ->
    s_tables (BootSource.store b)=tables b /\ s_globals (BootSource.store b)=globals b.
  Proof.
    intro K. unfold BootSource.store,Instantiate.after,Initializer.elements. rewrite K.
    match goal with |- s_tables (init_mems _ ?v ?i ?d ?ds)=_ /\ _ =>
      destruct (instantiation_properties.init_mems_preserve E v i d ds _ eq_refl)
      as [_ [T G]] end. split;[exact (eq_sym T)|exact (eq_sym G)].
  Qed.
  Local Opaque BootSource.rom BootSource.inst BootSource.store file.
  Definition ram b x y:=BootMemory.load (BootMemory.initial (datum b)) x y.
  Lemma linear b x y:BootSource.layout b ->
    Materialize.linear (s_mems (BootLaunch.loaded b x y)) (BootSource.inst b)=ram b x y.
  Proof.
    intro H. unfold Materialize.linear,BootLaunch.loaded. cbn [BootMemory.input s_mems].
    rewrite (proj1 (memory _ H)),(BootMemory.index _ H). reflexivity.
  Qed.
  Lemma pages b x y:BootSource.layout b -> BootMemory.blob x -> BootMemory.blob y ->
    mem_size (ram b x y)=128 /\ Linear.limit (ram b x y)=128.
  Proof.
    intros H X Y. split;[|reflexivity].
    change (BootMemory.length0 (ram b x y)/page_size=128).
    pose proof (BootMemory.capacity _ (proj2 (memory _ H))) as L.
    unfold ram. rewrite (BootMemory.size_ok _ _ (BootMemory.frame _ _ _ L X Y)),L. reflexivity.
  Qed.
  Definition desc b:=Descriptors.rows b [] (Deploy.types (Binary.ast b)).
  Definition tags b:=let ts:=inst_types (BootSource.inst b) in map (TypeKeys.tag ts) ts.
  Definition prefix b args data:=Snapshot.put (Snapshot.put
    (Rows.vector 2 0 args
    (Rows.vector 5 0 [7210288;1168;1049776;1200;2098352]
    (Rows.vector 6 0 (desc b)
    (Rows.vector 7 0 (tags b)
    (Rows.vector 8 0 [Records.pair Records.null 0]
    (Rows.labels (Binary.maps b) data))))))
    0 1 (Records.pair 128 128)) 0 0 (Records.pair 0 1).
  Definition build b x n y:=prefix b (map Linear.raw (BootLaunch.arguments x n y))
    (BootSparse.heap (datum b) x y).
  Lemma initial b x n y : BootSource.layout b -> mod_elem (Binary.ast b)=[] ->
    table_data (disp b)=[None] -> slots b=[7210288;1168;1049776;1200;2098352] ->
    BootMemory.blob x -> BootMemory.blob y ->
    image (BootLaunch.machine b x n y)=build b x n y.
  Proof.
    intros Q A T G X Y. destruct (objects _ A) as [L R].
    destruct (pages b x y Q X Y) as [S M].
    change (Rows.pack (@Materialize.view E (BootLaunch.loaded b x y) (BootSource.inst b)
      0 (BootLaunch.arguments x n y) (desc b) (Binary.maps b))=build b x n y).
    unfold Rows.pack,Materialize.view.
    cbn [Rows.index Rows.count Rows.current Rows.maximum Rows.arguments Rows.globals
      Rows.aliases Rows.descriptors Rows.signatures Rows.table Rows.blocks Rows.bytes].
    assert (K:Rows.keys (inst_globs (BootSource.inst b))=[]) by apply Rows.direct.
    rewrite K.
    rewrite (linear b x y Q),S,M.
    cbn [BootLaunch.loaded BootMemory.input s_tables s_globals]. rewrite L,R.
    unfold disp in T. unfold slots in G. rewrite T,G.
    pose proof (BootSparse.exact _ x y (proj2 (memory _ Q)) X Y) as B.
    unfold BootSparse.packed,BootSparse.bytes,BootMemory.bytes in B. unfold ram. rewrite B. reflexivity.
  Qed.
  Lemma layout:BootSource.layout file.
  Proof. destruct verified as [ts Q]. exact (BootSource.placed _ _ Q). Qed.
  Definition seed:=build file.
  Theorem exact x n y : BootMemory.blob x -> BootMemory.blob y ->
    image (BootLaunch.machine file x n y)=seed x n y.
  Proof. destruct static as [A [T [G W]]]. exact (initial _ _ _ _ layout A T G). Qed.
  Definition device:=Protection.device BootSource.rom [0].
  Lemma io x n y:Protection.limited true (Driver.local_port (BootLaunch.machine file x n y))=device.
  Proof.
    change (Protection.device BootSource.rom (writable file)=device).
    now rewrite (proj2 (proj2 (proj2 static))).
  Qed.
  Definition test x n y fuel:=BatchRun.run device fuel (seed x n y) Peripheral.Idle PhysicalState.empty.
  Theorem executes x n y fuel:BootMemory.blob x -> BootMemory.blob y ->
    let p:=BootLaunch.machine file x n y in
    Closed.run (Protection.limited true (Driver.local_port p)) fuel (image p)
      Peripheral.Idle PhysicalState.empty=test x n y fuel.
  Proof.
    intros X Y p. unfold p,test. now rewrite (io x n y),(exact x n y X Y),BatchRun.same.
  Qed.
End BootSeed.
