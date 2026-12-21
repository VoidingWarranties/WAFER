(* SPDX-License-Identifier: Apache-2.0 *)
(* Check a dense host configuration before materializing a single
   memory or table. The independent sparse path remains available
   without a host and does not have these desktop allocation limits. *)
From WAFER Require Export HostPool Allocation.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
Module HostSpace.
  Import HostPool.
  Local Open Scope N_scope.
  Definition table_sizes m:=map (fun t=>tt_limits (modtab_type t)) (mod_tables m).
  Definition volume p m:=small p (table_sizes m) (mod_mems m).
  Definition sane p:=
    seq.all (Mvp.bounded 65536) (mems p) &&
    seq.all (Mvp.bounded (2^32-1)) (tabs p).
  Definition valid p:=
    Forall (Mvp.limit 65536) (mems p) /\ Forall (Mvp.limit (2^32-1)) (tabs p).
  Theorem checks p:sane p=true <-> valid p.
  Proof.
    unfold sane,valid. rewrite andb_true_iff,!(Mvp.every _ _ _ (Mvp.bounds _)). reflexivity.
  Qed.
  Theorem expanded ls:
    N.of_nat (length (List.concat (map (fun l=>table_data (table l)) ls)))=units ls /\
    N.of_nat (length (List.concat (map (fun l=>memory_list.ml_data (mem_data (mem_mk l))) ls)))=units ls*65536.
  Proof.
    induction ls as [|l ls [T M]];[now split|].
    cbn [map List.concat units]. rewrite !app_length,!Nat2N.inj_add,T,M.
    pose proof (slots l) as A. pose proof (memory_length l) as B.
    unfold memory_list.mem_length in B. unfold tab_size in A. rewrite A,B. split;[reflexivity|ring].
  Qed.
  Definition allocated p m i vs:=@Allocation.extend EchoHost.hf (state p) m i vs.
  Definition table_words (s:EchoHost.store):=
    N.of_nat (length (List.concat (map table_data (s_tables s)))).
  Definition bytes (s:EchoHost.store):=
    N.of_nat (length (List.concat (map (fun m=>memory_list.ml_data (mem_data m)) (s_mems s)))).
  Lemma sum xs ys:units (xs++ys)=units xs+units ys.
  Proof. induction xs;[reflexivity|]. cbn [units app]. rewrite IHxs. lia. Qed.
  Theorem capacity p m i vs:volume p m=true <->
    table_words (allocated p m i vs)<=65536 /\
    bytes (allocated p m i vs)<=1048576.
  Proof.
    assert (X:s_tables (allocated p m i vs)=map table (tabs p++table_sizes m)).
    { unfold table_sizes. rewrite map_app,map_map. cbn [allocated Allocation.extend state s_tables].
      now rewrite map_map. }
    assert (Y:s_mems (allocated p m i vs)=map mem_mk (mems p++mod_mems m))
      by now rewrite map_app.
    unfold volume,table_words,bytes. rewrite storage,X,Y,!map_map,
      (proj1 (expanded _)),(proj2 (expanded _)),!sum. lia.
  Qed.
End HostSpace.
