(* SPDX-License-Identifier: Apache-2.0 *)
(* A finite host object space. The executable profile supplies typed
   callbacks, null tables, initially zero memories and scalar globals.
   Each namespace has its own compact WasmCert address sequence. *)
From WAFER Require Export EchoHost.
From Wasm Require Import datatypes operations typing instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
Module HostPool.
  Local Open Scope N_scope.
  Record pool:=Pool {
    funcs:list function_type; tabs:list datatypes.limits;
    mems:list datatypes.limits; globs:list global
  }.
  Definition empty:=Pool [] [] [] [].
  Definition function t:function_closure unit:=FC_func_host t tt.
  Definition table l:=Build_tableinst (repeat None (N.to_nat (lim_min l))) (lim_max l).
  Definition state p:EchoHost.store:=Build_store_record (map function (funcs p))
    (map table (tabs p)) (map mem_mk (mems p)) (globs p).
  Definition join a b:=Pool (funcs a++funcs b) (tabs a++tabs b)
    (mems a++mems b) (globs a++globs b).
  Definition plus_f a f:=Pool (funcs a++[f]) (tabs a) (mems a) (globs a).
  Definition plus_t a t:=Pool (funcs a) (tabs a++[t]) (mems a) (globs a).
  Definition plus_m a m:=Pool (funcs a) (tabs a) (mems a++[m]) (globs a).
  Definition plus_g a g:=Pool (funcs a) (tabs a) (mems a) (globs a++[g]).
  Lemma first {A} (xs ys:list A) x:nth_error (xs++x::ys) (length xs)=Some x.
  Proof. now rewrite nth_error_app2,Nat.sub_diag by lia. Qed.
  Lemma direct {A B} (f:A->B) xs ys x:
      nth_error (map f (xs++x::ys)) (length xs)=Some (f x).
  Proof. now rewrite nth_error_map,first. Qed.
  Lemma extract {A B} (f:A->B) xs k v:nth_error (map f xs) k=Some v ->
    exists x,In x xs /\ v=f x.
  Proof.
    rewrite nth_error_map. destruct (nth_error xs k) as [x|] eqn:E;[|discriminate].
    intro H. injection H as <-. exists x. split;[exact (nth_error_In _ _ E)|reflexivity].
  Qed.
  Lemma memory_length l:
    memory_list.mem_length (mem_data (mem_mk l))=lim_min l*65536.
  Proof.
    unfold mem_mk,memory_list.mem_length,memory_list.mem_make. cbn [mem_data memory_list.ml_data].
    rewrite repeat_length,N2Nat.id. change page_size with 65536. apply N.mul_comm.
  Qed.
  Lemma memory_size l:mem_size (mem_mk l)=lim_min l.
  Proof. unfold mem_size,operations.mem_length. rewrite memory_length. apply N.div_mul. discriminate. Qed.
  Lemma slots l:N.of_nat (tab_size (table l))=lim_min l.
  Proof. unfold tab_size,table. cbn [table_data]. now rewrite repeat_length,N2Nat.id. Qed.
  Fixpoint units (ls:list datatypes.limits) :=
    match ls with []=>0|l::ls=>lim_min l+units ls end.
  Definition small p tables memories:=
    (units (tabs p)+units tables <=?65536) &&
    (units (mems p)+units memories <=?16).
  Lemma storage p tables memories:small p tables memories=true <->
    units (tabs p)+units tables<=65536 /\ units (mems p)+units memories<=16.
  Proof. unfold small. now rewrite andb_true_iff,!N.leb_le. Qed.
End HostPool.
