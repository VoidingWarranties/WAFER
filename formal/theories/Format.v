(* SPDX-License-Identifier: Apache-2.0 *)
(* Data for the narrow OpenROAD powered structural grammar. The search
   program supplies spans of names in the original byte string, a cell
   inventory, a permutation and a proposed state mapping. *)
From Sable Require Export Powered Resolution.
From Coq Require Import Ascii String List Bool ZArith.
Import ListNotations CellLogic.
Module Format.
  Local Open Scope uint63_scope.
  Definition words := PArray.array int.
  Definition text := list int.
  Fixpoint ascii (s:string) : text :=
    match s with
    | EmptyString => []
    | String c s => of_Z (Z.of_N (N_of_ascii c)) :: ascii s
    end.
  Definition nl : text := [10].
  Definition byte (stream:words) (i:int) :=
    (PArray.get stream (i / 7) >> ((i mod 7) * 8)) land 255.
  Fixpoint take (stream:words) (p:int) (n:nat) : text :=
    match n with O => [] | S n => byte stream p :: take stream (p + 1) n end.
  Fixpoint equal (u v:text) :=
    match u,v with
    | [],[] => true
    | x::xs,y::ys => (x =? y) && equal xs ys
    | _,_ => false
    end.
  Fixpoint before (u v:text) : bool :=
    match u,v with
    | [],_::_ => true
    | x::xs,y::ys => if x =? y then before xs ys else x <? y
    | _,_ => false
    end.

  Record master := Master {
    cellname : text;
    inputs : list text;
    output : text;
    bodypins : bool;
    function : effect
  }.
  Definition make_master name pins output body effect :=
    Master (ascii name) (map ascii pins) (ascii output) body effect.
  Definition alias := Master [] [[]] [] false Buffer.
  Record row := Row {
    tag:int;
    name:int;
    item:device
  }.
  Record witness := Witness {
    raw: words;
    size: int;
    spans: words;
    declarations: words;
    instances: words;
    schedule: words
  }.
  Definition first : int := 45.
  Definition capacity w := first + PArray.length (spans w).
  Definition is_wire w i :=
    if i <? first then true else
    (i <? capacity w) && (PArray.get (spans w) (i - first) >> 40 =? 1).
  Definition symbol stream span :=
    take stream (span land 4294967295) (Z.to_nat (to_Z ((span >> 32) land 255))).
  Definition ports : list text := map ascii
    ["VGND";"VPWR";"clk";"ena";"rst_n";
     "ui_in[0]";"ui_in[1]";"ui_in[2]";"ui_in[3]";"ui_in[4]";"ui_in[5]";"ui_in[6]";"ui_in[7]";
     "uio_in[0]";"uio_in[1]";"uio_in[2]";"uio_in[3]";"uio_in[4]";"uio_in[5]";"uio_in[6]";"uio_in[7]";
     "uio_oe[0]";"uio_oe[1]";"uio_oe[2]";"uio_oe[3]";"uio_oe[4]";"uio_oe[5]";"uio_oe[6]";"uio_oe[7]";
     "uio_out[0]";"uio_out[1]";"uio_out[2]";"uio_out[3]";"uio_out[4]";"uio_out[5]";"uio_out[6]";"uio_out[7]";
     "uo_out[0]";"uo_out[1]";"uo_out[2]";"uo_out[3]";"uo_out[4]";"uo_out[5]";"uo_out[6]";"uo_out[7]"]%string.
  Definition tabulate {T:Set} (n:int) (blank:T) (f:int -> T) :=
    let put '(i,a) := (i + 1, PArray.set a i (f i)) in
    let a := PArray.make n blank in
    match to_Z n with
    | Z.pos p => snd (Resolution.loop put p (0,a))
    | _ => a
    end.
  Definition array_of {T:Set} (blank:T) (xs:list T) :=
    let put '(i,a) x := (i + 1,PArray.set a i x) in
    snd (fold_left put xs (0,PArray.make (Cut.code (List.length xs)) blank)).
  Definition names w :=
    tabulate (capacity w) [] (fun i =>
      if i <? first then nth (Z.to_nat (to_Z i)) ports []
      else symbol (raw w) (PArray.get (spans w) (i-first))).
  Definition library := PArray.array master.
  Definition blank := Row 0 0 (Device Passive [] 0 0).
  Definition count w := PArray.length (instances w) / 3.
  Definition triple x := [x land 2097151; (x >> 21) land 2097151; x >> 42].
  Definition entry (lib:library) w i :=
    let a := PArray.get (instances w) (3*i) in
    let b := PArray.get (instances w) (3*i+1) in
    let c := PArray.get (instances w) (3*i+2) in
    let t := a land 1023 in
    let m := PArray.get lib t in
    let ins := firstn (List.length (inputs m)) (triple b ++ triple c)%list in
    Row t ((a >> 10) land 1048575)
        (Device (function m) ins ((a >> 30) land 1048575) (a >> 50)).
  Definition rows lib w := tabulate (count w) blank (entry lib w).
  Definition sequence lib w :=
    let r := rows lib w in Cut.as_list (fun i => item (PArray.get r i)) (schedule w).
  Definition program lib w := Powered.Program (capacity w) (sequence lib w).
End Format.
