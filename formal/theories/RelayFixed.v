(* SPDX-License-Identifier: Apache-2.0 *)
(* Functions and tables are immutable between installations in MVP.
   This also holds across the spectest service and across re-entry
   into another module sharing the same store. *)
From Sable Require Export RelaySteps.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia Relations.Relation_Operators.
Import ListNotations.
Module RelayFixed.
  Import EchoHost.
  Definition fixed (s u:store):=s_funcs s=s_funcs u /\ s_tables s=s_tables u.
  Lemma id s:fixed s s.
  Proof. now split. Qed.
  Lemma trans s t u:fixed s t -> fixed t u -> fixed s u.
  Proof. intros [F G] [A B]. split;congruence. Qed.
  Lemma global s i j v u:@supdate_glob hf s i j v=Some u -> fixed s u.
  Proof.
    unfold supdate_glob. destruct (@sglob_ind hf s i j) as [k|];[|discriminate].
    change (@supdate_glob_s hf s k v=Some u -> fixed s u).
    unfold supdate_glob_s. destruct (nth_error _ _) as [w|];[|discriminate].
    injection 1 as <-. now split.
  Qed.
  Theorem step x s f es y t g ds:@opsem.reduce hf service x s f es y t g ds -> fixed s t.
  Proof.
    induction 1;try assumption;try (split;reflexivity).
    - destruct H5 as [_ K]. injection K as -> _. now split.
    - eapply global;eassumption.
  Qed.
  Definition objects (c:calls*store*frame*list administrative_instruction):=
    let '(_,s,_,_):=c in s.
  Theorem many a b:@reduce_trans hf service a b -> fixed (objects a) (objects b).
  Proof.
    induction 1.
    - destruct x as [[[x s] f] es],y as [[[y t] g] ds]. exact (step _ _ _ _ _ _ _ _ H).
    - apply id.
    - eapply trans;eassumption.
  Qed.
  Theorem invoke n x s i args y t r:RelaySteps.invoke n x s i args=Some (y,t,r) -> fixed s t.
  Proof. intro V. exact (many _ _ (RelaySteps.executes _ _ _ _ _ _ _ _ V)). Qed.
End RelayFixed.
