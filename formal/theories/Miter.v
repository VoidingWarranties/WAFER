(* SPDX-License-Identifier: Apache-2.0 *)
(* Small, fully reflected translation validator for a three-input cone.
   A disagreement on any output yields a model of the exact checked CNF.
   Variables 0 and 1 are reserved by SMTCoq. 2,3,4 are the inputs.
   5 is forced low by the final unit clause. *)
From Coq Require Import List Bool Uint63.
From SMTCoq.PArray Require Import PArray.
From SMTCoq Require Import State Trace.
Import Sat_Checker.

Module Miter.
  Local Open Scope uint63_scope.
  Local Open Scope array_scope.
  Definition predicate := bool -> bool -> bool -> bool.
  Definition block (bad : predicate) (a b c : bool) : array int :=
    (make 4 0).[0 <- if a then 5 else 4].[1 <- if b then 7 else 6]
       .[2 <- if c then 9 else 8].[3 <- if bad a b c then 11 else 10].

  Definition formula (bad : predicate) : dimacs :=
    (make 9 (make 1 11))
      .[0 <- block bad false false false].[1 <- block bad true false false]
      .[2 <- block bad false true false].[3 <- block bad true true false]
      .[4 <- block bad false false true].[5 <- block bad true false true]
      .[6 <- block bad false true true].[7 <- block bad true true true].

  Definition rho (x y c : bool) : Valuation.t :=
    fun i => if i =? 2 then x else if i =? 3 then y else
             if i =? 4 then c else i =? 0.

  Lemma wf x y c : Valuation.wf (rho x y c).
  Proof. split; [reflexivity | discriminate]. Qed.

  Lemma witness (bad : predicate) x y c :
    bad x y c = true -> valid (rho x y c) (formula bad) = true.
  Proof.
    destruct x,y,c; intros H; unfold formula, block; rewrite H; vm_compute; reflexivity.
  Qed.

  Definition resolve (out i j : int) := Res out ((make 2 i).[1 <- j]).
  Import ListNotations.
  Definition certificate :=
    Certif 17 ([resolve 9 0 1; resolve 10 2 3; resolve 11 4 5; resolve 12 6 7;
                resolve 13 9 10; resolve 14 11 12; resolve 15 13 14;
                resolve 16 15 8], resolve 0 0 0) 16.
  Definition check (bad : predicate) := checker (formula bad) certificate.
  Local Opaque checker valid.
  Theorem sound (bad : predicate) :
    check bad = true -> forall x y c, bad x y c = false.
  Proof.
    unfold check. intros H x y c. destruct (bad x y c) eqn:E; [|reflexivity].
    exfalso. exact (@checker_correct (formula bad) certificate H
                        (rho x y c) (wf x y c) (witness bad x y c E)).
  Qed.

  Definition slice := bool -> bool -> bool -> bool * bool.
  Definition differs (f g : slice) : predicate :=
    fun a b c =>
      let '(lo, hi) := f a b c in let '(lo', hi') := g a b c in
      (xorb lo lo' || xorb hi hi')%bool.
  Theorem equivalent f g :
    check (differs f g) = true -> forall a b c, f a b c = g a b c.
  Proof.
    intros H a b c. pose proof (sound _ H a b c) as E.
    unfold differs in E.
    destruct (f a b c) as [[] []], (g a b c) as [[] []]; congruence || discriminate || reflexivity.
  Qed.
End Miter.
