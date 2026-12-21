(* SPDX-License-Identifier: Apache-2.0 *)
(* (module
     (global $g (mut i32) (i32.const 40))
     (func $inc global.get $g i32.const 1 i32.add global.set $g)
     (start $inc)
     (func (export "next") (result i32) call $inc global.get $g)) *)
From WAFER Require Export BootReplay.
From Coq Require Import NArith List.
Import ListNotations.
Module BootCounter.
  Local Open Scope N_scope.
  Definition bytes:=[0;97;115;109;1;0;0;0;1;8;2;96;0;0;96;0;1;127;3;3;2;0;1;
    6;6;1;127;1;65;40;11;7;8;1;4;110;101;120;116;0;1;8;1;0;10;18;2;9;0;35;0;
    65;1;106;36;0;11;6;0;16;0;35;0;11].
  Theorem prepared:BootReplay.delivered bytes 0 [] 834133 1.
  Proof.
    apply (BootReplay.run bytes 834133 1 eq_refl). vm_compute. reflexivity.
  Qed.
End BootCounter.
