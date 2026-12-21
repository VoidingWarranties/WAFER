(* SPDX-License-Identifier: Apache-2.0 *)
(* Canonical loader ABI. A row is six 32-bit unsigned words. Perform
   comparisons at full precision. An overflowing prediction cannot be
   mistaken for its low bits on the wire. *)
From WAFER Require Export Compact TypeKeys.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
From Coq Require Import Sorting.Mergesort Sorting.Permutation Structures.Orders.
Module Journal.
  Local Open Scope N_scope.
  Module D:=Declarations.
  Module B:=Binary.
  Module U:=Claims.
  Module P:=Compact.
  Definition none:=2^32-1.
  Definition start b :=
    match B.start b with
    | Some s=>let '(Mk_funcidx k):=modstart_func s in N.of_nat k
    | None=>none end.
  Record row := Row { op:N; arg1:N; arg2:N; arg3:N; arg4:N; arg5:N }.
  Definition words r := [op r;arg1 r;arg2 r;arg3 r;arg4 r;arg5 r].
  Lemma distinct r s : words r=words s -> r=s.
  Proof. destruct r,s. unfold words. cbn. congruence. Qed.
  Definition result rs:=BlockStart.byte (hd_error rs).
  Definition signatures b :=
    let keys:=TypeKeys.dictionary (map snd (B.types b)) in
    map (fun '(pc,Tf ps rs)=>Row 1 pc (D.len ps) (result rs)
          (TypeKeys.rank TypeKeys.dec keys (Tf ps rs)) 0) (B.types b).
  Module Ending <: Orders.TotalLeBool.
    Definition t := Blocks.entry.
    Definition leb (x y:t):=snd (fst x)<=?snd (fst y).
    Lemma leb_total x y : leb x y=true \/ leb y x=true.
    Proof. unfold leb. rewrite !N.leb_le. lia. Qed.
  End Ending.
  Module Events:=Mergesort.Sort Ending.
  Definition block (x:Blocks.entry) := let '(pc,last,alt):=x in Row 7 pc last alt 0 0.
  Definition blocks b:= map block (Events.sort (B.maps b)).
  Lemma same_blocks b : Permutation (map block (B.maps b)) (blocks b).
  Proof. apply Permutation_map,Events.Permuted_sort. Qed.
  Definition imported b (us:list U.slot) :=
    flat_map (fun '(x,(i,_))=>match imp_desc x with
      | ID_func k=>[Row 2 (N.of_nat k) 0 0 (N.of_nat i) 0]
      | _=>[] end) (combine (B.imports b) us).
  Definition native b :=
    map (fun '(k,f)=>Row 2 (N.of_nat k) (D.entry f) (D.total (D.locals f)) none 0)
      (combine (B.functions b) (B.bodies b)).
  Definition dimension tag host l :=
    match lim_max l with
    | None=>Row tag (lim_min l) 0 0 host 0
    | Some n=>Row tag (lim_min l) 1 n host 0 end.
  Definition dimensions b us :=
    map (fun '(i,l)=>dimension 3 (N.of_nat i) l) (U.tables us) ++
    map (fun t=>dimension 3 none (tt_limits (modtab_type t))) (B.tables b) ++
    map (fun '(i,l)=>dimension 4 (N.of_nat i) l) (U.memories us) ++
    map (dimension 4 none) (B.memories b).
  Definition global_row host g :=
    let v:=g_val g in let z:=Linear.raw v in
    Row 5 (BlockStart.byte (Some (typeof v)))
      (match g_mut g with MUT_immut=>0|MUT_mut=>1 end) (z mod 2^32) (z/2^32) host.
  Definition globals b us :=
    map (fun '(i,g)=>global_row (N.of_nat i) g) (U.globals us) ++
    map (fun v=>global_row none (Allocation.glob v))
      (combine (B.globals b) (P.inits us (B.ast b))).
  Definition export_row (p:N*module_export) :=
    let '(pos,x):=p in let n:=D.len (modexp_name x) in
    let r:=Row 6 pos n in
    match modexp_desc x with
    | MED_func (Mk_funcidx k)=>r 0 (N.of_nat k) 0
    | MED_table (Mk_tableidx k)=>r 1 (N.of_nat k) 0
    | MED_mem (Mk_memidx k)=>r 2 (N.of_nat k) 0
    | MED_global (Mk_globalidx k)=>r 3 (N.of_nat k) 0 end.
  Fixpoint patches pos fs :=
    match fs with
    | []=>[]
    | Mk_funcidx i::xs=>Row 9 pos (N.of_nat i) 0 0 0::patches (pos+1) xs end.
  Definition elements b us :=
    flat_map (fun '(n,e)=>patches (N_of_int n) (modelem_init e))
      (combine (P.elements us (B.ast b)) (B.elements b)).
  Definition data b us :=
    map (fun '(n,(pos,d))=>Row 8 (N_of_int n) pos (D.len (moddata_init d)) 0 0)
      (combine (P.data us (B.ast b)) (B.data b)).
  Definition rows b us :=
    signatures b ++ blocks b ++ imported b us ++ native b ++ dimensions b us ++
    globals b us ++ map export_row (B.exports b) ++ elements b us ++ data b us.
  Definition stream rs:=flat_map words rs.
  Lemma size rs : D.len (stream rs)=6*D.len rs.
  Proof.
    unfold D.len,stream. induction rs as [|r rs IH];[reflexivity|].
    cbn [flat_map]. rewrite app_length,Nat2N.inj_add.
    change (N.of_nat (length (words r))) with 6. cbn [length]. lia.
  Qed.
  Lemma unique rs ss : stream rs=stream ss -> rs=ss.
  Proof.
    unfold stream. revert ss. induction rs as [|[a b c d e f] rs IH];
      intros [|[u v w x y z] ss];try reflexivity;try discriminate.
    cbn [flat_map words op arg1 arg2 arg3 arg4 arg5 app]. intro E.
    inversion E. f_equal. now apply IH.
  Qed.
End Journal.
