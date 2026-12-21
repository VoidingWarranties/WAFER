(* SPDX-License-Identifier: Apache-2.0 *)
(* Uniform lifting rule for arithmetic. The premises concern the two
   raw operands, the decoded byte, and a genuine WasmCert reduction. *)
From WAFER Require Export NumericEntry.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine NumericPath Retire.
Module NumericInstruction.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Inductive arguments := one (v:value) | two (x y:value).
  Definition inputs a vs := match a with one v=>v::vs | two x y=>y::x::vs end.
  Definition arity a := match a with one _=>true | _=>false end.
  Definition setup a := (if arity a then 29 else 43)%nat.
  Definition left a := Linear.raw (match a with one v=>v | two v _=>v end).
  Definition right a := Linear.raw (match a with one v=>v | two _ v=>v end).
  Definition code a inst :=
    map MemoryStep.const (rev (inputs a []))++[AI_basic inst].
  Inductive outcome := ok (v:value) | failed (cause:N).
  Definition out r := match r with ok v=>[MemoryStep.const v] | _=>[AI_trap] end.
  Definition conforms s limit r :=
    match r with
    | ok v => calculated s limit (Linear.raw v) 0
    | failed f => f<>0 /\ exists v, calculated s limit v f
    end.
  Definition verifies x a limit r :=
    forall s, issue s -> s Op=x -> s Data=left a -> s Y=right a ->
      conforms s limit r.
  Definition post rom mut snap s base vs n b r :=
    match r with
    | ok v => exists t,
      successful rom mut snap s base (v::vs) n
        (StackPort.added snap (base+N.of_nat (length vs)) (Linear.raw v)) t b
    | failed f=>trapped rom mut snap s n (f+1)
    end.
  Definition refines x a inst limit r :=
    forall rom mut snap s i b base vs,
    at_pc rom snap s i base (inputs a vs) ->
    Reader.byte i=Some (x,b) ->
    reduce_simple (code a inst) (out r) /\
    exists n, (0<n<=setup a+limit+14)%nat /\ post rom mut snap s base vs n b r.
  Theorem lift x a inst limit r :
    Choice.classify x=Choice.Arithmetic -> NumericEntry.unary x=arity a ->
    reduce_simple (code a inst) (out r) ->
    verifies x a limit r -> refines x a inst limit r.
  Proof.
    intros K U R V rom mut snap s i b base vs P E. split;[exact R|].
    assert (I:exists z,NumericEntry.launched rom mut snap s (setup a) b base vs x
                     (left a) (right a) z).
    { destruct a.
      - exact (NumericEntry.one rom mut snap s i b base x v vs P E K U).
      - exact (NumericEntry.two rom mut snap s i b base x _ _ vs P E K U). }
    destruct I as [u [T O X D Y0 F H A G C0]]. specialize (V u O X D Y0).
    destruct r as [v|f].
    - destruct V as [k [t [L [Q [N [W Z]]]]]].
      destruct (preserved _ _ _ Q) as [B J].
      destruct (NumericExit.write rom mut snap t _ N Z ltac:(lia) W)
        as [T1 [O1 [S P1]]].
      exists (setup a+k+14)%nat. split;[lia|]. exists (StackPort.result t).
      assert (B1:t SP=base+N.of_nat (length vs)) by lia.
      rewrite B1 in T1.
      pose proof (Retire.trans _ _ _ B (NumericExit.frame _ N)) as Y1.
      pose proof (Pop.trans _ _ _ G (proj1 Y1)) as G1.
      split.
      + exact (join _ _ _ _ _ _ _ _ _ _
          (join _ _ _ _ _ _ _ _ _ _ T (omit _ _ _ _ _ _ _ _ (internal _ _ _ Q _ _ _)))
          (omit _ _ _ _ _ _ _ _ T1)).
      + split.
        * constructor.
          -- exact (ready _ _ _ _ _ (position _ _ _ _ _ _ P) G1 O1 S (located _ _ _ _ C0 Y1)).
          -- cbn [length]. rewrite Nat2N.inj_succ. lia.
          -- rewrite P1,B1,<-H. now apply Operands.pushed.
        * split;[exact G1|]. intros q j M J0. apply Operands.put;[exact M|lia].
    - destruct V as [M [v [k [t [L [Q [N [W Z]]]]]]]].
      destruct (NumericExit.fault t N ltac:(congruence)) as [S F0].
      exists (setup a+k+1)%nat. split;[lia|]. exists (step t). split.
      + exact (join _ _ _ _ _ _ _ _ _ _
          (join _ _ _ _ _ _ _ _ _ _ T (omit _ _ _ _ _ _ _ _ (internal _ _ _ Q _ _ _)))
          (omit _ _ _ _ _ _ _ _ (pulse _ _ _ _ (proj1 (proj2 N)) eq_refl ltac:(discriminate)))).
      + now rewrite S,F0,Z.
  Qed.
End NumericInstruction.
