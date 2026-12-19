(* SPDX-License-Identifier: Apache-2.0 *)
(* Non-vacuity of the source-to-invocation bridge. The loop and recursive
   examples need no assumed return path. All byte offsets are inferred. *)
From Sable Require Export ClosedSource.
From Coq Require Import List NArith Strings.Byte.
From Wasm Require Import datatypes.
Import ListNotations.
Module Examples.
  Local Open Scope N_scope.
  Module C:=ClosedSource.
  Definition unit extra body:=
    Binary.preamble ++ [1;4;1;96;0;0;3;2;1;0] ++ extra ++
    [7;5;1;1;120;0;0;10;4+Declarations.len body;1;2+Declarations.len body;0]++
    body++[11].
  Definition spin:=unit [] [3;64;12;0;11].
  Definition recurse:=unit [] [16;0].
  Definition fault:=unit [] [0].
  Definition null:=unit [4;4;1;112;0;1] [65;0;17;0;0].
  Definition full:=unit [5;4;1;1;0;0] [65;1;64;0;26].
  Definition empty:=unit [] [].
  Definition padded:=unit [] [65;128;128;128;128;0;26].
  Definition suite:=[spin;recurse;fault;null;full;empty;padded].
  Theorem live : Forall (fun rom=>C.invocation rom O [] None) suite.
  Proof.
    assert (H:forallb (fun rom=>C.admitted rom [x78] 0 0 [] None) suite=true).
    { vm_compute. reflexivity. }
    rewrite forallb_forall in H. apply Forall_forall.
    intros rom I. apply (C.bootable _ [x78] 0). exact (H _ I).
  Qed.
  Theorem add : C.invocation SampleImage.bytes O [] (Some T_i32).
  Proof. apply (C.bootable _ WasmPilot.name 0). vm_compute. reflexivity. Qed.
End Examples.
