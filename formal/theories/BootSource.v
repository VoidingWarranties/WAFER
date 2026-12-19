(* SPDX-License-Identifier: Apache-2.0 *)
(* Structural facts about the actual validator ROM used by the
   arbitrary-input theorem. No reduction of 8 MiB arrays here. *)
From Sable Require Export ClosedSource BootInstance.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module BootSource.
  Module C:=ClosedSource.
  Module E:=C.E.
  Module U:=Deploy.
  Module B0:=Binary.
  Module A:=Allocation.
  Local Open Scope N_scope.
  Definition args x n y := [WasmPilot.i32 (Z.of_N x);WasmPilot.i32 (Z.of_N n);
                           WasmPilot.i32 (Z.of_N y)].
  Definition ps := [T_i32;T_i32;T_i32].
  Definition result:=Some T_i32.
  Definition rom:=boot_bytes.
  Definition key:=BootInstance.entry_name.
  Definition top:=Build_limits 128 (Some 128).
  Definition datum bs:=Build_module_data (Mk_memidx O)
    [BI_const (WasmPilot.i32 1024)] bs.
  Definition layout b := let m:=B0.ast b in
    mod_mems m=[top] /\ exists bs,mod_data m=[datum bs] /\ length bs=137%nat.
  Definition fingerprint b :=
    let m:=B0.ast b in
    match mod_mems m,mod_data m with
    | [l],[Build_module_data (Mk_memidx O) [BI_const v] bs]=>
      eqtype.eq_op l top && eqtype.eq_op v (WasmPilot.i32 1024) && Nat.eqb (length bs) 137
    | _,_=>false end.
  Lemma arranged b : fingerprint b=true -> layout b.
  Proof.
    unfold fingerprint,layout. destruct (mod_mems _) as [|a [|a' l]];try discriminate.
    destruct (mod_data _) as [|[[[|n]] [|f [|g es]] bs] [|d ds]];try discriminate.
    all:destruct f;try discriminate. rewrite !andb_true_iff,!Catalog.same_type,Nat.eqb_eq.
    intros [[H K] L]. subst. split;[reflexivity|exists bs;split;[reflexivity|exact L]].
  Qed.
  Definition test :=
    match C.examine rom with
    | Some (b,es)=>C.at_name key 1 0 ps result (B0.ast b) es && fingerprint b
    | _=>false end.
  Definition inst b:=A.fresh empty_store_record (B0.ast b) [].
  Definition store b:=Instantiate.after empty_store_record (B0.ast b) [].
  Record checked b es : Prop := {
    parsed:B0.source rom b;
    frozen:BootImage.image (BinaryCases.ast b)=boot_descriptor;
    placed:layout b;
    validated:C.examine rom=Some (b,es);
    report:C.at_name key 1 0 ps result (B0.ast b) es=true;
    installed:C.prepare rom=Install.Success b [] es [] (store b,inst b,
      map (A.export (inst b)) (mod_exports (B0.ast b)),None)
  }.
  Local Opaque boot_bytes C.examine Instantiate.after A.fresh.
  Lemma identify : test=true -> exists b es,checked b es.
  Proof.
    unfold test. destruct (C.examine rom) as [[b es]|] eqn:Y;[|discriminate].
    rewrite andb_true_iff. intros [T K]. apply arranged in K.
    destruct (C.examined _ _ _ Y) as [B [_ [V F]]].
    destruct BootInstance.checked_boot as [x [ts [s [i [xs [R0 [L [_ [W _]]]]]]]]].
    rewrite <- BinaryCases.boot in R0. unfold rom in B. pose proof (proj2 (B0.exact _ _) B) as P.
    rewrite P in R0. injection R0 as <-.
    change (instantiate E.host_function_eqType E.host_instance empty_store_record (B0.ast b) []
        (s,i,xs,None)) in W.
    pose proof (C.success _ _ _ _ Y W) as H.
    destruct (U.prepare E.host_instance tt _ _ _ _ _ _ _ _ _ _ _ _ _ H F)
      as [_ [_ [_ [_ [J [A0 [G _]]]]]]].
    subst i s xs. exists b,es. constructor;assumption.
  Qed.
  Lemma entry b es x count y : checked b es ->
    U.entry (B0.ast b) [] O (args x count y) result.
  Proof.
    intros [_ _ _ Y T _]. destruct (C.examined _ _ _ Y) as [_ [_ [V _]]].
    destruct (C.first key 1 0 (args x count y) result (B0.ast b) es T) as [_ X].
    exact (proj1 (Exports.invoke _ _ _ _ _ _ _ V X (Nat.le_refl 0))).
  Qed.
  Lemma valid b es : checked b es ->
    let m:=B0.ast b in
    Mvp.typing m [] es /\ U.fits false empty_store_record rom b [] [] /\
    Instantiate.bounds empty_store_record m []=true /\
    U.complete empty_store_record (store b) m [] /\
    StoreShape.shape (store b) (inst b) (U.context m []).
  Proof.
    intros [_ _ _ Y T H] m. destruct (C.examined _ _ _ Y) as [_ [_ [V F]]].
    apply (Install.exact E.host_instance tt) in H. destruct H as [_ [[_ Q] J]].
    apply (Instantiate.exact E.host_instance tt _ _ _ [] es _ V Q) in J.
    unfold Instantiate.run in J. destruct (Instantiate.bounds _ _ _) eqn:X in J;[|discriminate].
    split;[exact V|]. split;[exact F|]. split;[exact X|]. split.
    - exact (Segments.functions_stay _ _ _ (Segments.applied _ _ _ X)).
    - exact (StoreShape.installed E.host_instance tt empty_store_record m [] [] es _
        V Q (U.objects_ok _ _ _ _ _ _ F) (proj1 (U.specification _ _ _ (proj1 V))) X).
  Qed.
  Theorem verified : exists b es,checked b es.
  Proof. apply identify. vm_compute. reflexivity. Qed.
End BootSource.
