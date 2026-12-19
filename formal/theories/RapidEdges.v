(* SPDX-License-Identifier: Apache-2.0 *)
(* End-to-end checks of the three boundary cases in test/station.py.
   Every test has a single loader run. Calls share their previous store. *)
From Sable Require Export RapidCalls.
From Coq Require Import List NArith.
Import ListNotations RapidCalls.
Module RapidEdges.
  Local Open Scope N_scope.
  (* sparse_maximum.wasm *)
  Definition maximum := RapidBoot.Input (List.concat [
[0;97;115;109;1;0;0;0;1;13;3;96;0;1;127;96;1;127;1;127;96;0;0;3;8;7;0;0;1;0;2;0;2;4;8;1;112;0;255;255;255;255;15;5;5;1;0;128;128;4;7;33;5;3;105;110;100;0;2;4;119;111;114;100];
[0;3;3;98;97;100;0;4;4;103;114;111;119;0;5;3;115;101;116;0;6;9;13;2;0;65;126;11;1;1;0;65;126;11;1;0;10;58;7;7;0;65;127;45;0;0;11;4;0;65;0;11;7;0;32;0;17;0;0;11;7;0;65;124];
[40;2;0;11;9;0;65;126;66;127;55;3;0;11;6;0;65;1;64;0;11;10;0;65;127;65;244;1;58;0;0;11;11;16;2;0;65;125;11;3;65;66;88;0;65;126;11;2;0;90]]) 0 [] 2439837 1.
  Definition maximum_calls:list observation := [
  (* 1 *) Seen (Some ([119;111;114;100],[])) 280 0 (Some 1509966080);
  (* 2 *) Seen (Some ([105;110;100],[0])) 225 6 None;
  (* 3 *) Seen (Some ([105;110;100],[4294967294])) 546 0 (Some 90);
  (* 4 *) Seen (Some ([105;110;100],[4294967295])) 211 6 None;
  (* 5 *) Seen (Some ([98;97;100],[])) 263 5 None;
  (* 6 *) Seen (Some ([103;114;111;119],[])) 228 0 (Some 4294967295);
  (* 7 *) Seen (Some ([119;111;114;100],[])) 280 0 (Some 1509966080);
  (* 8 *) Seen (Some ([115;101;116],[])) 314 0 None;
  (* 9 *) Seen (Some ([105;110;100],[4294967294])) 546 0 (Some 244)].
  (* growth_persists.wasm *)
  Definition growth := RapidBoot.Input [0;97;115;109;1;0;0;0;1;5;1;96;0;1;127;3;3;2;0;0;5;4;1;1;0;2;7;15;2;4;103;114;111;119;0;0;4;108;97;115;116;0;1;10;18;2;6;0;65;1;64;0;11;9;0;65;255;255;7;45;0;0;11] 0 [] 738971 1.
  Definition growth_calls:list observation := [
  (* 1 *) Seen (Some ([103;114;111;119],[])) 238 0 (Some 0);
  (* 2 *) Seen (Some ([108;97;115;116],[])) 223 5 None;
  (* 3 *) Seen (Some ([103;114;111;119],[])) 238 0 (Some 1);
  (* 4 *) Seen (Some ([108;97;115;116],[])) 308 0 (Some 0);
  (* 5 *) Seen (Some ([103;114;111;119],[])) 228 0 (Some 4294967295)].
  (* typed_arguments.wasm *)
  Definition raw := RapidBoot.Input (List.concat [
[0;97;115;109;1;0;0;0;1;22;4;96;1;124;1;124;96;1;125;1;125;96;1;126;1;126;96;2;127;127;1;127;3;5;4;0;1;2;3;7;20;4;2;0;120;0;0;2;207;128;0;1;0;0;2;3;115;117;109;0;3;10;24;4];
[4;0;32;0;11;4;0;32;0;11;4;0;32;0;11;7;0;32;0;32;1;106;11]]) 0 [] 1133772 1.
  Definition raw_calls:list observation := [
  (* 1 *) Seen (Some ([0;120],[18442240474082181138])) 186 0 (Some 18442240474082181138);
  (* 2 *) Seen (Some ([207;128],[4286578689])) 186 0 (Some 4286578689);
  (* 3 *) Seen (Some ([],[18446744073709551615])) 186 0 (Some 18446744073709551615);
  (* 4 *) Seen (Some ([115;117;109],[40;2])) 314 0 (Some 42)].

  Theorem loader:Forall RapidBoot.verified [maximum;growth;raw].
  Proof. apply RapidBoot.verify. vm_compute. reflexivity. Qed.
  Theorem exercise:Forall2 claim [maximum;growth;raw] [maximum_calls;growth_calls;raw_calls].
  Proof. apply verify;[exact loader|vm_compute;reflexivity]. Qed.

  (* Bit-level negative controls. *)
  Definition invokes := Some ([115;117;109],[40;2]).
  Example mutation:
    execution (RapidBoot.bytes raw) true None [Seen invokes 314 0 (Some 43)]=false /\
    execution (RapidBoot.bytes raw) true None [Seen invokes 313 0 (Some 42)]=false /\
    execution (RapidBoot.bytes raw) true None [Seen invokes 315 0 (Some 42)]=false /\
    execution (RapidBoot.bytes raw) true None [Seen invokes 314 6 None]=false.
  Proof. vm_compute. now repeat split. Qed.
End RapidEdges.
