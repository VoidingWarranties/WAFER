(* SPDX-License-Identifier: Apache-2.0 *)
(* Compare the mutable part of the post-store, including unexported
   globals, memory limits and every byte. The reduction and device
   invariants account for all immutable objects. *)
From WAFER Require Export RelayBank.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
Module RelayEqual.
  Import EchoHost.
  Local Open Scope N_scope.
  Definition item x y:=Z.eqb (Byte.unsigned x) (Byte.unsigned y).
  Lemma byte x y:item x y=true -> x=y.
  Proof. unfold item. rewrite Z.eqb_eq. intro E.
    now rewrite <-(Byte.repr_unsigned x),<-(Byte.repr_unsigned y),E. Qed.
  Fixpoint same {A} (eq:A->A->bool) xs ys:bool:=match xs,ys with
    | [],[]=>true
    | x::xs,y::ys=>if eq x y then same eq xs ys else false
    | _,_=>false end.
  Theorem list_same {A} eq (H:forall x y:A,eq x y=true -> x=y) xs ys:
    same eq xs ys=true -> xs=ys.
  Proof.
    revert ys. induction xs as [|x xs IH];destruct ys as [|y ys];cbn [same];try discriminate.
    - reflexivity.
    - destruct (eq x y) eqn:E;[|discriminate]. intro W. now rewrite (H x y E),(IH ys W).
  Qed.
  Definition mem a b:=
    if Coqlib.option_eq N.eq_dec (mem_max_opt a) (mem_max_opt b) then
      let d:=mem_data a in let f:=mem_data b in
      item (ml_init d) (ml_init f) && same item (ml_data d) (ml_data f)
    else false.
  Lemma memory_same a b:mem a b=true -> a=b.
  Proof.
    destruct a as [[i xs] m],b as [[j ys] n]. unfold mem.
    cbn [ml_init ml_data mem_data mem_max_opt].
    destruct (Coqlib.option_eq N.eq_dec m n) as [->|];[|discriminate].
    rewrite andb_true_iff. intros [E K]. now rewrite (byte _ _ E),(list_same item byte _ _ K).
  Qed.
  Definition equal (s t:store):=
    if list_eq_dec global_eq_dec (s_globals s) (s_globals t) then
      same mem (s_mems s) (s_mems t)
    else false.
  Theorem exact (s t:store):RelayFixed.fixed s t -> equal s t=true -> s=t.
  Proof.
    destruct s as [fs ts ms gs],t as [fs' ts' ms' gs'].
    unfold equal. cbn [s_funcs s_tables s_mems s_globals].
    unfold RelayFixed.fixed. cbn [s_funcs s_tables]. intros [-> ->].
    destruct (list_eq_dec global_eq_dec gs gs') as [->|];[|discriminate].
    intro E. now rewrite (list_same mem memory_same _ _ E).
  Qed.
End RelayEqual.
