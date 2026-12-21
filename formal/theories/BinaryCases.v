(* SPDX-License-Identifier: Apache-2.0 *)
(* Cross-check the independent pilot and boot decoders. Exercise the
   malformed/invalid boundary without using WABT or a host parser. *)
From WAFER Require Export Binary FullAdd BootImage BootFiles BootDecode WasmPilot.
From Wasm Require Import instantiation_spec.
From Coq Require Import List NArith Bool.
Import ListNotations.
Module BinaryCases.
  Local Open Scope N_scope.
  Definition ast m:=BootDecode.Pack (Binary.ast m) (map Declarations.entry (Binary.bodies m))
    (Binary.maps m).
  Theorem add :
    option_map ast (Binary.decode SampleImage.bytes)=Some (BootDecode.Pack WasmPilot.program [33] []).
  Proof. vm_compute. reflexivity. Qed.
  Definition accepted xs :=
    match Binary.decode (Binary.preamble++xs) with Some _=>true|_=>false end.
  Definition single ops :=
    [3;2;1;0;10;2+N.of_nat (length ops);1;N.of_nat (length ops)]++ops.
  Example optional :
    map accepted [ [];[0;1;0];[0;2;1;65;1;1;0;0;2;0;255;2;1;0;0;1;0];
      [1;130;0;128;0]; single [0;11];single [0;65;128;128;128;128;0;11];
      single [0;4;64;4;127;5;11;5;3;64;11;11;11];
      single [0;14;2;0;0;0;11];single [0;17;0;0;11];
      single [1;255;255;255;255;15;127;11] ]=repeat true 10.
  Proof. vm_compute. reflexivity. Qed.
  Example rejected :
    map accepted [ [1;0];[1;1;0;1;1;0];[4;1;0;1;1;0];[1;1;0;255];[3;2;1;0];[12;1;0];
      [0;0];[0;2;1;255];[0;2;2;65];[0;2;0];[1;2;0;0];
      single [0;5;11];single [0;2;64;5;11;11];single [0;4;64;5;5;11;11];
      single [0;11;11];single [0;3;64;11];single [0;17;0;1;11];
      single [0;64;128;0;11];single [0;14;1;0;11];single [0;192;11];single [0;252;0;11];
      single [2;255;255;255;255;15;127;1;127;11] ]=repeat false 22.
  Proof. vm_compute. reflexivity. Qed.
  Theorem boot : option_map ast (Binary.decode boot_bytes)=Reader.run BootDecode.rom boot_bytes.
  Proof. vm_compute. reflexivity. Qed.

  Theorem validated :
    exists f ts,Binary.source boot_bytes f /\ BootImage.image (ast f)=boot_descriptor /\
      module_typing (Binary.ast f) [] ts /\ Forall (Declarations.placed boot_bytes) (Binary.bodies f) /\
      NoDup (map Blocks.key (Binary.maps f)).
  Proof.
    destruct BootImage.frozen_rom as [x [ts [E [D T0]]]].
    rewrite <-boot in E. destruct (Binary.decode boot_bytes) as [f|] eqn:G;[|discriminate].
    injection E as <-. apply Binary.exact in G.
    assert (L:Declarations.len boot_bytes<2^32) by (vm_compute;reflexivity).
    exists f,ts. exact (conj G (conj D (conj T0 (proj2 (Binary.layout _ _ L G))))).
  Qed.
End BinaryCases.
