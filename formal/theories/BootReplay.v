(* SPDX-License-Identifier: Apache-2.0 *)
(* Check producer and answer together, starting from reset. *)
From Sable Require Export BootSeed Publication InstallCases.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module BootReplay.
  Local Open Scope N_scope.
  Local Opaque BootSource.rom BootSeed.file BootLaunch.machine BootSeed.test Publication.verdict.
  Definition launch xs n ys:=BootLaunch.machine BootSeed.file xs n ys.
  Definition finished xs n ys clocks z :=
    let p:=launch xs n ys in
    Closed.run (Protection.limited true (Driver.local_port p)) (N.to_nat clocks)
      (image p) Peripheral.Idle PhysicalState.empty=Some z /\ N.of_nat (Closed.clocks z)=clocks.
  Definition delivered xs n ys clocks code:=
    exists z, finished xs n ys clocks z /\
      CaptureLog.outcome (Publication.verdict xs n ys z)=code.
  Fixpoint count n a:= match n with O=>a|S k=>count k (N.succ a) end.
  Lemma counter n a:count n a=N.of_nat n+a.
  Proof. revert a. induction n;intros;[reflexivity|]. cbn [count]. rewrite IHn. lia. Qed.
  Definition verify xs n ys clocks code:=
    match BootSeed.test xs n ys (N.to_nat clocks) with
    | None=>false
    | Some z=>(count (Closed.clocks z) 0=?clocks) &&
        (CaptureLog.outcome (Publication.verdict xs n ys z)=?code)
    end.
  Lemma result xs n ys clocks code:BootMemory.blob xs -> BootMemory.blob ys ->
    verify xs n ys clocks code=true <-> delivered xs n ys clocks code.
  Proof.
    intros X Y. unfold verify,delivered,finished,launch. rewrite (BootSeed.executes xs n ys _ X Y).
    destruct (BootSeed.test _ _ _ _) as [z|].
    - rewrite andb_true_iff,!N.eqb_eq,counter,N.add_0_r. split.
      + intros [C H]. exists z. auto.
      + intros [u [[E C] H]]. injection E as ->. auto.
    - split;[discriminate|intros [? [[H _] _]];discriminate].
  Qed.
  Lemma rejected xs n ys clocks r:delivered xs n ys clocks (1+Receipt.code r) ->
    exists z,finished xs n ys clocks z /\
      Publication.verdict xs n ys z=Some (Compact.Rejected r).
  Proof.
    intros [z [K V]]. exists z. split;[exact K|].
    destruct (Publication.verdict _ _ _ _) as [[k|b is es us]|];
      try destruct k;destruct r;try discriminate;reflexivity.
  Qed.
  Lemma prepared xs n ys clocks:delivered xs n ys clocks 1 ->
    exists z,finished xs n ys clocks z /\ exists b is es us,
      Publication.verdict xs n ys z=Some (Compact.Prepared b is es us).
  Proof. intros [z [K V]]. exists z. split;[exact K|]. exact (proj1 (CaptureLog.ready xs n ys (CaptureLog.capture z)) V). Qed.
  Definition closed xs clocks code:=verify xs 0 [] clocks code.
  Definition bounded xs:=(Declarations.len xs<=?BootMemory.limit) && forallb (fun x=>x<?256) xs.
  Lemma small xs:bounded xs=true <-> BootMemory.blob xs.
  Proof.
    unfold bounded,BootMemory.blob.
    rewrite andb_true_iff,N.leb_le,forallb_forall,Forall_forall. setoid_rewrite N.ltb_lt. reflexivity.
  Qed.
  Lemma run xs clocks code:bounded xs=true -> closed xs clocks code=true ->
    delivered xs 0 [] clocks code.
  Proof.
    intros X H. exact (proj1 (result xs 0 [] clocks code (proj1 (small xs) X) (proj1 (small []) eq_refl)) H).
  Qed.
End BootReplay.
