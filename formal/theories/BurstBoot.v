(* SPDX-License-Identifier: Apache-2.0 *)
(* Recheck a specific byte sequence against the exact boot ROM. The
   execution hint is an upper bound in compressed steps, never evidence
   of acceptance. The result must also match the sparse receipt check. *)
From WAFER Require Export Burst BootRam BootReplay.
From Coq Require Import NArith Bool List.
Import ListNotations.
Module BurstBoot.
  Local Open Scope N_scope.
  Definition run xs n ys fuel:=
    match Burst.run (Protection.limited true BootRam.device) fuel (BootRam.start xs n ys) with
    | None=>None
    | Some (m,c,k)=>Some (k,CaptureLog.outcome (RamRead.decision xs n ys m c)) end.
  Theorem delivers xs n ys fuel k code:
    BootMemory.blob xs -> n<2^32 -> BootMemory.blob ys ->
    run xs n ys fuel=Some (k,code) -> BootReplay.delivered xs n ys k code.
  Proof.
    intros X N Y. unfold run. destruct (Burst.run _ _ _) as [[[m c] j]|] eqn:E;[|discriminate].
    intro A. injection A as <- <-.
    destruct (Burst.sound _ _ _ (Burst.restrict _ _ _ true (BootRam.service xs n ys))
      _ _ _ _ _ _ (BootRam.initial _ _ _ X N Y) E) as [z [V [T [<- K]]]].
    exists z. split;[exact (conj V K)|]. now rewrite (RamRead.verdict xs n ys m z T).
  Qed.
  Definition closed xs fuel:=run xs 0 [] fuel.
  Theorem verify xs fuel k code:BootReplay.bounded xs=true ->
    closed xs fuel=Some (k,code) -> BootReplay.delivered xs 0 [] k code.
  Proof.
    intro X. exact (delivers xs 0 [] fuel k code (proj1 (BootReplay.small _) X)
      eq_refl (proj1 (BootReplay.small []) eq_refl)).
  Qed.
End BurstBoot.
