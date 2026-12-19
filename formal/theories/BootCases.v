(* SPDX-License-Identifier: Apache-2.0 *)
(* Small complete input images for the exact boot program. These
   candidates are bytes. No guest image or precomputed answer is
   supplied to the processor. *)
From Sable Require Export BootReplay.
From Coq Require Import NArith List.
Import ListNotations.
Module BootCases.
  Local Open Scope N_scope.
  Definition file xs:=Binary.preamble++xs.
  Definition body ops:=file (InstallCases.fn ops).
  Definition unfinished:=body [0].
  Definition extension:=body [0;192;11].
  Definition invalid:=file [5;4;1;1;2;1].
  Definition external:=file (InstallCases.unit++[2;7;1;1;97;1;98;0;0]).
  Definition segment:=file (InstallCases.mem0++InstallCases.data InstallCases.const [7]).
  Definition over:=body [1;128;128;2;127;11].
  Definition padded:=file [1;130;0;128;0].
  Definition custom payload:=file ([0;17;0]++payload).
  Definition copied payload:=file ([5;3;1;0;1;11;22;1;0;65;0;11;16]++payload).
  Definition init ops:=file (InstallCases.unit++[3;2;1;0;7;5;1;1;120;0;0;8;1;0;
    10;4+Declarations.len ops;1;2+Declarations.len ops;0]++ops++[11]).
  Definition normal:=init [].
  Definition trap:=init [0].
  (* An import of a.b with signature [] -> []. *)
  Definition little x:=[x;0;0;0].
  Definition catalog:=flat_map little [36;1;37;1;0;38;0;64;0]++[97;98].
End BootCases.
