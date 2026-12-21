(* SPDX-License-Identifier: Apache-2.0 *)
(* Check declarations, permutation, single drivers, loop freedom, supply
   separation, clock distribution and the state cut of the structural
   program. Every statement, including a dangling clock load, is visited. *)
From WAFER Require Export Exact.
From Coq Require Import List Bool String.
Import ListNotations CellLogic Format.
Module Structure.
  Local Open Scope string_scope.
  Local Open Scope list_scope.
  Local Open Scope uint63_scope.
  Definition indices n := Exact.range n (fun x => x).
  Definition digits b := (48 <=? b) && (b <=? 57).
  Fixpoint pattern (num:bool) (s:text) : text :=
    match s with
    | [] => []
    | c::cs => if digits c then
                 if num then pattern true cs else 64::pattern true cs
               else if c =? 64 then [0] else c::pattern false cs
    end.
  Definition wire_forms := map ascii
   ["_@_";"net@";"w@";"net";"clknet_leaf_@_clk";"clknet_@_clk";"clknet_@_@_@_clk";
    "arity";"condition";"num_done";"num_sign";"num_sticky";"num_subtract";
    "\address[@] ";"\aux[@] ";"\bp[@] ";"\cp[@] ";"\data[@] ";"\fp[@] ";
    "\group_count[@] ";"\header[@] ";"\high_group[@] ";"\leb_return[@] ";
    "\max_pages[@] ";"\num_a[@] ";"\num_b[@] ";"\num_c[@] ";"\num_count[@] ";
    "\num_ea[@] ";"\num_eb[@] ";"\num_fault[@] ";"\num_hits[@] ";"\num_state[@] ";
    "\op[@] ";"\pages[@] ";"\pc[@] ";"\resume[@] ";"\sp[@] ";"\state[@] ";
    "\step[@] ";"\trap_code[@] ";"\w@[@] ";"\y[@] "].
  Definition instance_forms := map ascii
   ["FILLER_@_@";"ANTENNA_@";"_@_";"TAP_TAPCELL_ROW_@_@";"PHY_EDGE_ROW_@_Left_@";
    "PHY_EDGE_ROW_@_Right_@";"clkbuf_@_clk";"clkbuf_@_@_@_clk";"clkbuf_leaf_@_clk";
    "clkload@";"fanout@";"hold@";"input@";"load_slew@";"max_cap@";"max_length@";
    "wire@"] ++ [pattern false (ascii route_top); pattern false (ascii route_top) ++ ascii "_@"].
  Definition labels w :=
    let nm := names w in
    (PArray.length nm =? capacity w) &&
    forallb (fun j =>
      let i := first+j in let n := PArray.get nm i in
      let span := PArray.get (spans w) j in
      let forms := if is_wire w i then wire_forms else instance_forms in
      ((span >> 40) <=? 1) &&
      (((span land 4294967295) + ((span >> 32) land 255)) <=? size w) &&
      ((j =? 0) || before (PArray.get nm (i-1)) n) &&
      existsb (equal (pattern false n)) forms)
      (indices (PArray.length (spans w))).

  Definition unique (limit:int) (xs:list int) :=
    let add '(ok,a) i :=
      (ok && (i <? limit) && negb (PArray.get a i), PArray.set a i true) in
    fst (fold_left add xs (true,PArray.make limit false)).
  Definition schedule_ok w :=
    let n := count w in
    let ord := Cut.as_list (fun i => i) (schedule w) in
    (PArray.length (instances w) =? 3*n) &&
    (PArray.length (schedule w) =? n) && unique n ord.
  Definition identifiers lib w :=
    let rs := rows lib w in
    let decl := Cut.as_list (fun i => i) (declarations w) in
    let used := filter (fun i => negb (i =? 0))
        (Exact.range (count w) (fun i => name (PArray.get rs i))) in
    (capacity w <? 1048576) && (count w <? 1048576) &&
    (PArray.length rs =? count w) &&
    (Cut.code (List.length used) + PArray.length (declarations w) =? PArray.length (spans w)) &&
    forallb (fun i => (first <=? i) && is_wire w i) decl &&
    forallb (fun i => (first <=? i) && negb (is_wire w i)) used &&
    unique (capacity w) (decl ++ used).

  Definition ports_ok lib w r :=
    let d := item r in let m := PArray.get lib (tag r) in
    (tag r <? PArray.length lib) &&
    Nat.eqb (List.length (args d)) (List.length (inputs m)) &&
    (if tag r =? 0 then (name r =? 0) && (dest d <? first)
       else negb (name r =? 0)) &&
    forallb (fun i => (2 <=? i) && is_wire w i) (args d) &&
    (match behavior d with
     | Passive => dest d =? 0
     | _ => (21 <=? dest d) && is_wire w (dest d)
     end) &&
    match behavior d with
    | Rising => (4 <=? slot d) && Aig.prior Cut.last (slot d)
    | _ => slot d =? 0
    end.
  Definition declarations_ok lib w :=
    let rs := rows lib w in
    forallb (fun i => ports_ok lib w (PArray.get rs i)) (indices (count w)).

  (* The only transitions from undriven to clock are buffer copies.
     Combinational gates, D pins and macro outputs require data. *)
  Inductive class := Empty | Clock | Data.
  Definition is_data x := match x with Data => true | _ => false end.
  Definition is_clock x := match x with Clock => true | _ => false end.
  Definition driven x := match x with Empty => false | _ => true end.
  Definition classify (s:bool * PArray.array class) d :=
    let '(ok,a) := s in
    let read := PArray.get a in
    let drive v := (ok && negb (driven (read (dest d))) && driven v,
                    PArray.set a (dest d) v) in
    match behavior d with
    | Passive => (ok && forallb (fun i => driven (read i)) (args d),a)
    | Buffer => drive (read (hd 0 (args d)))
    | Combinational _ =>
        drive (if forallb (fun i => is_data (read i)) (args d) then Data else Empty)
    | Rising => drive Data
    end.
  Definition reg_keys ds := flat_map (fun d =>
    match behavior d with Rising => [slot d] | _ => [] end) ds.
  Definition cut_keys := filter (fun x => negb (x =? 1)) Powered.codes.
  Definition in_set xs :=
    fold_left (fun a i => PArray.set a i true) xs (PArray.make 1285 false).
  Definition registers_ok ds :=
    let ks := reg_keys ds in
    let real := in_set ks in let logical := in_set cut_keys in
    Nat.eqb (List.length ks) 619 && unique 1285 ks &&
    forallb (PArray.get logical) ks && forallb (PArray.get real) cut_keys.
  Definition pin_types n := tabulate n Empty (fun i =>
    if i =? 2 then Clock else if (3 <=? i) && (i <? 21) then Data else Empty).
  Definition drivers w ds :=
    let initial := pin_types (capacity w) in
    let '(ok,a) := fold_left classify ds (true,initial) in
    let read := PArray.get a in
    ok && (PArray.length a =? capacity w) &&
    forallb (fun d =>
      match behavior d with
      | Rising => is_clock (read (hd 0 (args d))) &&
                  is_data (read (nth 1 (args d) 0))
      | _ => true
      end) ds &&
    forallb (fun i => is_data (read i)) Powered.outputs &&
    forallb (fun i => driven (read i)) (Cut.as_list (fun i => i) (declarations w)).
  Definition check lib w :=
    labels w && schedule_ok w && identifiers lib w && declarations_ok lib w &&
    let ds := sequence lib w in registers_ok ds && drivers w ds.
End Structure.
