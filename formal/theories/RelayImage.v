(* SPDX-License-Identifier: Apache-2.0 *)
(* A command addresses one resident module. The immutable descriptor
   prefix is the ordinary install image. A table can also name a
   function allocated by another module after this guest was loaded.
   Map every additional store address to a service descriptor. Only
   table metadata can select an index beyond the declared functions. *)
From WAFER Require Export RelayWorld.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
Module RelayImage.
  Import EchoHost RelayWorld.
  Local Open Scope N_scope.
  Definition addresses (s:store) i:=inst_funcs i++List.seq O (length (s_funcs s)).
  Definition extend s i:=Build_instance (inst_types i) (addresses s i) (inst_tab i)
    (inst_memory i) (inst_globs i).
  Definition outside f:=FrameClock.encoded (Descriptors.service (@cl_type hf f)).
  Definition rows (s:store) g:=
    let b:=file g in Descriptors.rows b (imports g) (Deploy.types (Binary.ast b))
      ++map outside (s_funcs s).
  Definition initial (s:store) g a:=
    let i:=allocation g in let t:=Materialize.dispatch (s_tables s) i in
    let m:=Materialize.linear (s_mems s) i in
    Rows.pack (Rows.Bundle (N.of_nat (Session.index a)) (Declarations.len (table_data t))
      (mem_size m) (Linear.limit m) (Session.args a) [] [] (rows s g)
      (map (TypeKeys.tag (inst_types i)) (inst_types i))
      (map (Materialize.slot s (extend s i)) (table_data t)) (Binary.maps (file g)) []).
  Lemma external s i j f:nth_error (s_funcs s) j=Some f ->
    nth_error (addresses s i) (length (inst_funcs i)+j)=Some j.
  Proof.
    intro E. unfold addresses. rewrite nth_error_app2 by lia.
    replace (length (inst_funcs i)+j-length (inst_funcs i))%nat with j by lia.
    assert (L:(j<length (s_funcs s))%nat) by (apply nth_error_Some;congruence).
    destruct (nth_error (List.seq O (length (s_funcs s))) j) as [a|] eqn:A.
    - pose proof (@nth_error_nth _ _ _ _ O A) as Y. rewrite seq_nth in Y by assumption. now subst.
    - apply nth_error_None in A. rewrite seq_length in A. lia.
  Qed.
  Lemma local s i j k:nth_error (inst_funcs i) j=Some k ->
    nth_error (addresses s i) j=Some k.
  Proof.
    intro E. unfold addresses. rewrite nth_error_app1;[exact E|].
    apply nth_error_Some. congruence.
  Qed.
End RelayImage.
