(* SPDX-License-Identifier: Apache-2.0 *)
(* Arithmetic state helpers. Left shifts lose only the top bit. *)
From Sable Require Export Carry IntegerIssue.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath.
Module Stages.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition odd a := truth (field 0 1 a).
  Lemma bit a : flag (odd a)=a mod 2.
  Proof.
    unfold odd. rewrite NumWords.low. symmetry. apply BusStep.one. apply N.mod_lt;lia.
  Qed.
  Lemma parity a : a=2*(a/2)+flag (odd a).
  Proof. rewrite bit. apply N.div_mod;lia. Qed.
  Lemma predecessor n x : 0<x -> x<modulus n -> clip n (modulus n+x-1)=x-1.
  Proof.
    intros A B. unfold clip.
    replace (modulus n+x-1) with (x-1+1*modulus n) by lia.
    rewrite N.Div0.mod_add. apply N.mod_small;lia.
  Qed.
  Lemma tick s :
    backed s -> 0 < s Count -> compute (Logic.dec U.n) s pins=s Count-1.
  Proof.
    intros B0 A0. exact (predecessor 7 _ A0 (Machine.bound _ B0 Count)).
  Qed.
  Lemma shift n a : field 0 n a*2=(a*2) mod modulus (S n).
  Proof.
    rewrite NumWords.low,successor,N.mul_comm,(N.mul_comm a 2). unfold clip.
    apply N.mod_unique with (a/modulus n).
    - pose proof (N.mod_lt a (modulus n) (nz n)). lia.
    - pose proof (N.div_mod a (modulus n) (nz n)). nia.
  Qed.
  Lemma shl s (a:signal 64) : compute (U.shl a) s pins=compute a s pins*2 mod 2^64.
  Proof.
    change (field 0 63 (compute a s pins)*2+0=compute a s pins*2 mod 2^64).
    now rewrite N.add_0_r,shift.
  Qed.
  Lemma shr s (a:signal 64) : backed s -> compute (U.shr a) s pins=compute a s pins/2.
  Proof.
    intro B0. change ((compute a s pins/2) mod 2^63=compute a s pins/2).
    apply N.mod_small. apply N.Div0.div_lt_upper_bound. exact (NumWords.bound _ a _ B0).
  Qed.
  Lemma once s p r :
    running s p -> observation r=false -> r<>State -> r<>Done ->
    step s r=execute (Cycle.operation (number p)) s pins r.
  Proof.
    intros O E S D. rewrite (NumericPath.run s p r O E S). unfold Cycle.clear_done.
    destruct (reg_eq_dec Done r);[congruence|reflexivity].
  Qed.
  Lemma same_mode s p (q:arithmetic) :
    running s p -> p<>Finish -> step s NState=number q ->
    running (step s) q /\ moves s 1 (step s).
  Proof.
    intros R P H. split;[exact (proceed _ _ _ R P H)|exact (NumericPath.tick (fire _ _ R))].
  Qed.
End Stages.
