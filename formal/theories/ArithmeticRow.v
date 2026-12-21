(* SPDX-License-Identifier: Apache-2.0 *)
(* Byte-level interface to the numeric instruction theorems. Latencies
   here start at issue and end with the arithmetic Finish clock. *)
From WAFER Require Export FloatTrunc FromInteger Resize IntegralOp FloatMulDiv FloatRoot
  FloatAdd FloatMin ShiftClock CountClock WordConversion.
From Coq Require Import List Bool NArith ZArith Lia.
Import ListNotations NumericInstruction.
Module ArithmeticRow.
  Local Open Scope N_scope.
  Record row:=describe {
    unary:bool;
    source:value_type;
    target:value_type;
    inst:basic_instruction;
    limit:nat
  }.
  Definition accepts d a:=
    match a with
    |one x=>unary d && types_agree (source d) x
    |two x y=>negb (unary d) && types_agree (source d) x && types_agree (source d) y
    end.
  Definition correct t o:=match o with
    |ok v=>typeof v=t
    |failed f=>1<=f<=3
    end.
  Definition covers x d:=forall a, accepts d a=true ->
    exists n o,refines x a (inst d) n o /\ (n<=limit d)%nat /\ correct (target d) o.
  Lemma shifts w y :
    (ShiftClock.cycles w y <= N.to_nat (WasmWord.width w)+2)%nat.
  Proof.
    unfold ShiftClock.cycles,ShiftBits.amount.
    pose proof (WasmWord.width_positive w). pose proof (N.mod_lt y (WasmWord.width w) ltac:(lia)). lia.
  Qed.
  Lemma quotient w sg r x y :
    correct (WasmWord.ty w) (DivSpec.response w sg r x y).
  Proof.
    unfold DivSpec.response,DivControl.fault.
    destruct (y =? 0),(DivControl.overflow w sg r x y),w;repeat split;compute;discriminate.
  Qed.
  Lemma trunc u w sg x : correct (WasmWord.ty w) (IntRange.outcome u w sg x).
  Proof.
    unfold IntRange.outcome,IntRange.check. destruct (FloatFields.special u x),
      (IntRange.fits w sg (Truncate.integer u x)),w;repeat split;compute;discriminate.
  Qed.
  Ltac use pf :=
    let H:=type of pf in
    let D:=eval cbv beta zeta in H in
    match D with
    | refines _ _ _ ?n ?o =>
      exists n,o;split;[exact pf|split;
        [first [apply Nat.le_refl|apply shifts]|first [reflexivity|apply quotient|apply trunc]]]
    end.
  Ltac one_arg pf :=
    intros [[a|a|a|a]|x y] H;try discriminate H;use (pf a).
  Ltac two_args pf :=
    intros [x|[a|a|a|a] [b|b|b|b]] H;try discriminate H;use (pf a b).
End ArithmeticRow.
