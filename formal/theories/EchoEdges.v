(* SPDX-License-Identifier: Apache-2.0 *)
(* Raw Wasm and import catalogs, bound to examples/*.wat by
   formal/station/fixtures.py. Call histories are chronological and
   cumulative. Neither the RTL nor the loader proposes a proof premise. *)
From Sable Require Export EchoCheck.
From Coq Require Import List NArith.
Import ListNotations EchoCheck.
Module EchoEdges.
  Local Open Scope N_scope.
  Definition aliases := RapidBoot.Input
    (List.concat [
[0;97;115;109;1;0;0;0;1;12;3;96;0;0;96;0;1;127;96;1;127;0;2;28;3;3;101;110;118;1;103;3;127;1;3;101;110;118;1;103;3;127;1;3;101;110;118;1;104;3;127;1;3;5;4;0;1;2;1;7;45;6;4;108];
[101;102;116;3;0;5;114;105;103;104;116;3;1;5;111;116;104;101;114;3;2;4;110;101;120;116;0;1;4;115;116;111;112;0;2;4;114;101;97;100;0;3;8;1;0;10;36;4;9;0;35;0;65;1;106;36;1;11;11;0;35;1;65;1];
[106;36;0;35;1;11;7;0;32;0;36;1;0;11;4;0;35;0;11]]) 2
    (List.concat [
[72;0;0;0;3;0;0;0;75;0;0;0;1;0;0;0;3;0;0;0;127;0;0;0;1;0;0;0;40;0;0;0;0;0;0;0;76;0;0;0;3;0;0;0;79;0;0;0;1;0;0;0;3;0;0;0;127;0;0;0;1;0;0;0];
[40;0;0;0;0;0;0;0;101;110;118;103;101;110;118;104]]) 1825451 1.
  Definition hosted := RapidBoot.Input
    (List.concat [
[0;97;115;109;1;0;0;0;1;22;4;96;4;127;124;126;125;1;124;96;0;0;96;0;1;127;96;2;124;127;1;124;2;72;5;3;101;110;118;5;98;101;103;105;110;0;1;3;101;110;118;4;101;99;104;111;0;0;3;101;110;118;6;111];
[102;102;115;101;116;3;127;0;3;101;110;118;6;109;101;109;111;114;121;2;0;128;128;4;3;101;110;118;5;116;97;98;108;101;1;112;0;255;255;255;255;15;3;4;3;2;3;1;7;52;6;5;98;101;103;105;110;0;0;6;100;105;114;101];
[99;116;0;1;6;111;102;102;115;101;116;3;0;4;108;97;115;116;0;2;8;105;110;100;105;114;101;99;116;0;3;4;116;114;97;112;0;4;8;1;0;9;7;1;0;35;0;11;1;1;10;44;3;7;0;65;127;45;0;0;11;21;0;65];
[127;45;0;0;32;0;66;127;67;0;0;0;128;32;1;17;0;0;11;12;0;65;127;65;33;58;0;0;16;0;0;11;11;14;2;0;35;0;11;2;65;63;0;65;127;11;1;90]]) 9
    (List.concat [
[68;1;0;0;6;0;0;0;74;1;0;0;1;0;0;0;1;0;0;0;4;0;0;0;1;0;0;0;4;0;0;0;0;0;0;0;75;1;0;0;6;0;0;0;81;1;0;0;1;0;0;0;2;0;0;0;2;0;0;0;1;0;0;0];
[2;0;0;0;0;0;0;0;82;1;0;0;6;0;0;0;88;1;0;0;1;0;0;0;0;0;0;0;89;1;0;0;0;0;0;0;127;0;0;0;0;0;0;0;89;1;0;0;6;0;0;0;95;1;0;0;1;0;0;0;3;0;0;0];
[127;0;0;0;0;0;0;0;0;1;0;0;0;0;0;0;96;1;0;0;3;0;0;0;99;1;0;0;5;0;0;0;0;0;0;0;104;1;0;0;0;0;0;0;64;0;0;0;0;0;0;0;104;1;0;0;3;0;0;0;107;1;0;0];
[4;0;0;0;0;0;0;0;111;1;0;0;4;0;0;0;124;0;0;0;0;0;0;0;115;1;0;0;3;0;0;0;118;1;0;0;6;0;0;0;3;0;0;0;127;0;0;0;0;0;0;0;254;255;255;255;0;0;0;0;124;1;0;0];
[3;0;0;0;127;1;0;0;6;0;0;0;2;0;0;0;0;0;1;0;0;0;0;0;0;0;0;0;0;0;0;0;133;1;0;0;3;0;0;0;136;1;0;0;5;0;0;0;1;0;0;0;255;255;255;255;0;0;0;0;0;0;0;0];
[0;0;0;0;117;110;117;115;101;100;116;117;110;117;115;101;100;109;117;110;117;115;101;100;102;117;110;117;115;101;100;103;101;110;118;98;101;103;105;110;101;110;118;101;99;104;111;127;124;126;125;101;110;118;111;102;102;115;101;116;101;110;118;109];
[101;109;111;114;121;101;110;118;116;97;98;108;101]]) 2912033 1.
  Definition invoke (k xs:list N):EchoChoice.command:=Some (k,xs).
  Definition next:=invoke [110;101;120;116] [].
  Definition stop:=invoke [115;116;111;112] [255].
  Definition read_back:=invoke [114;101;97;100] [].
  Definition writes:=[
    Seen None 341 0 None [];
    Seen next 436 0 (Some 42) [];
    Seen stop 211 1 None [];
    Seen read_back 186 0 (Some 255) []].
  Definition nan:=18442240474082181138.
  Definition sign:=9223372036854775808.
  Definition end_of_table:=4294967294.
  Definition signals:=[(127,42);(124,nan);(126,4);(125,2141895628)].
  Definition loaded b x:=[(127,b);(124,x);(126,18446744073709551615);(125,2147483648)].
  Definition last:=invoke [108;97;115;116] [].
  Definition begin_call:=invoke [98;101;103;105;110] [].
  Definition direct:=invoke [100;105;114;101;99;116] [42;nan;4;2141895628].
  Definition indirect x j:=invoke [105;110;100;105;114;101;99;116] [x;j].
  Definition trap:=invoke [116;114;97;112] [].
  Definition initial:list event:=[[]].
  Definition first:=[[];[];signals;loaded 90 sign].
  Definition second:=first++[[]].
  Definition after_trap:=second++[loaded 33 nan].
  Definition traffic:=[
    Seen None 117 0 None initial;
    Seen last 280 0 (Some 90) initial;
    Seen begin_call 117 0 None [[];[]];
    Seen direct 130 0 (Some nan) [[];[];signals];
    Seen (indirect sign end_of_table) 722 0 (Some sign) first;
    Seen (indirect 7 0) 551 6 None first;
    Seen (indirect 7 4294967295) 537 6 None first;
    Seen trap 411 1 None second;
    Seen last 280 0 (Some 33) second;
    Seen (indirect nan end_of_table) 722 0 (Some nan) after_trap].
  Theorem alias_boot:RapidBoot.verified aliases.
  Proof. apply RapidBoot.certify. Time vm_compute. reflexivity. Qed.
  Theorem host_boot:RapidBoot.verified hosted.
  Proof. apply RapidBoot.certify. Time vm_compute. reflexivity. Qed.
  Theorem globals:claim aliases writes.
  Proof. apply checked;[exact alias_boot|vm_compute;reflexivity]. Qed.
  Theorem callbacks:claim hosted traffic.
  Proof. apply checked;[exact host_boot|vm_compute;reflexivity]. Qed.
  (* Rewinding a write after a trap, skipping a start, eliding a call,
     changing one type and quieting a signalling NaN must all fail. *)
  Example mutation:
    test aliases (firstn 3 writes++[Seen read_back 186 0 (Some 42) []])=false /\
    test hosted (tl traffic)=false /\
    test hosted [Seen None 117 0 None []]=false /\
    test hosted (firstn 3 traffic++[Seen direct 130 0 (Some nan)
      [[];[];[(125,42);(124,nan);(126,4);(125,2141895628)]]])=false /\
    test hosted (firstn 3 traffic++[Seen direct 130 0 (Some (nan+2^51)) [[];[];signals]])=false.
  Proof. vm_compute. now repeat split. Qed.
End EchoEdges.
