(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export Install BinaryCases.
From Wasm Require Import interpreter_func instantiation_func.
From Coq Require Import NArith List.
Import ListNotations.
Module InstallCases.
  Local Open Scope N_scope.
  Module E:=interpreter_func.EmptyHost.
  Definition classify x :=
    match @Install.run E.host_function_eqType empty_store_record [] 32767 (Binary.preamble++x) with
    | Install.Failed k=>Some k | _=>None end.
  Definition unit:=[1;4;1;96;0;0].
  Definition fn x:=unit++BinaryCases.single x.
  Definition mem0:=[5;3;1;0;0].
  Definition table0:=[4;4;1;112;0;0].
  Definition const:=[65;0;11].
  Definition glob:=[6;6;1;127;0]++const.
  Definition data offset payload:=[11;6+N.of_nat (length payload);1;0]++
    offset++[N.of_nat (length payload)]++payload.
  Example groups :
    map classify [
      [];[1;130;0;128;0];fn [0;11];fn [0;0;106;26;11];mem0++data const [];
      unit++[2;7;1;1;97;1;98;0;0];
      mem0++data const [7];table0++[9;6;1;0;65;1;11;0];
      fn [1;128;128;2;127;11];fn [0;192;11]
    ]=[None;None;None;None;None;Some Install.Unlinked;Some Install.Segment;
       Some Install.Segment;Some Install.Exhausted;Some Install.BadBytes].
  Proof. vm_compute. reflexivity. Qed.
  Example invalid :
    map classify [
      fn [0;26;11];fn [0;12;1;11];fn [0;66;0;36;0;11];
      fn [0;65;1;4;127;65;1;11;26;11];fn [0;65;1;14;0;1;11];
      [1;6;1;96;0;2;127;127];[5;5;1;0;129;128;4];
      [5;4;1;1;2;1];[5;5;2;0;0;0;0];[4;7;2;112;0;0;112;0;0];
      mem0++[7;7;2;0;2;0;0;2;0];
      mem0++glob++data [35;0;11] [];
      unit++[2;7;1;1;97;1;98;0;0;8;1;1]
    ]=repeat (Some Install.Invalid) 13.
  Proof. vm_compute. reflexivity. Qed.
End InstallCases.
