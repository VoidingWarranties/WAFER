(* SPDX-License-Identifier: Apache-2.0 *)
(* Read published globals without launching or modifying the image. *)
From Sable Require Export Station.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module GlobalRead.
  Local Open Scope N_scope.
  Definition desc j:=MED_global (Mk_globalidx j).
  Fixpoint lookup key names:=
    match names with
    | []=>None
    | Build_module_export k d::tail=>
      if Receipt.same (map Byte.to_N k) key then
        match d with MED_global (Mk_globalidx j)=>Some j|_=>None end
      else lookup key tail end.
  Definition read b (prev:option Station.bank) key:=
    match lookup key (mod_exports (Binary.ast b)) with
    | None=>None
    | Some j=>let m:=match prev with
                     | Some p=>Station.cells p
                     | None=>SparseGuest.build b O [] end in
              RamPort.global m (N.of_nat j) end.
  Definition fetch s key:=match s with
    | Station.Idle g prev=>read (Station.file g) prev key
    | _=>None end.
  Theorem selected key names j:lookup key names=Some j ->
    exists k,map Byte.to_N k=key /\ In (Build_module_export k (desc j)) names.
  Proof.
    induction names as [|[k d] tail IH];[discriminate|]. cbn [lookup].
    destruct (Receipt.same _ _) eqn:X.
    - destruct d as [| | |[idx]];try discriminate. intro H. injection H as ->.
      exists k. split;[now apply Receipt.equal|now left].
    - intro H. destruct (IH H) as [n [V Y]]. exists n. split;[assumption|now right].
  Qed.
  Theorem exported k names j:NoDup (map modexp_name names) ->
    In (Build_module_export k (desc j)) names ->
    lookup (map Byte.to_N k) names=Some j.
  Proof.
    induction names as [|[n d] tail IH];[contradiction|].
    intros U [H|H];cbn [lookup].
    - injection H as -> ->. now rewrite (proj2 (Receipt.equal _ _) eq_refl).
    - apply NoDup_cons_iff in U as [V T]. destruct (Receipt.same _ _) eqn:E.
      + apply Receipt.equal,Entry.bytes in E. subst n. exfalso. apply V.
        exact (in_map modexp_name _ _ H).
      + exact (IH T H).
  Qed.
  Theorem exact {A} b es prev snap (s:store_record A) i k j x:
    Mvp.typing (Binary.ast b) [] es ->
    In (Build_module_export k (desc j)) (mod_exports (Binary.ast b)) ->
    nth_error (inst_globs i) j=Some x ->
    Variables.globals snap s i ->
    IndexRam.models (match prev with
      | Some p=>Station.cells p|None=>SparseGuest.build b O [] end) snap ->
    exists g,nth_error (s_globals s) x=Some g /\
      read b prev (map Byte.to_N k)=Some (Linear.raw (g_val g)).
  Proof.
    intros [_ [_ [_ [_ [_ [_ [U _]]]]]]] E K [_ G] D. destruct (G _ _ K) as [g [T H]].
    exists g. split;[exact T|]. unfold read. rewrite (exported k _ _ U E).
    rewrite (RamPort.global_read _ _ D). exact H.
  Qed.
End GlobalRead.
