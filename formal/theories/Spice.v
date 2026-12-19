(* SPDX-License-Identifier: Apache-2.0 *)
(* The accepted SPICE language is deliberately specific to the HD deck.
   Read the entire deck. Every selected subcircuit has exactly one
   definition, a canonical header and a body of supported devices. *)
From Sable Require Export Capture BlockData Exact.
From Coq Require Import List String Bool ZArith.
Import ListNotations Format.
Module Spice.
  Local Open Scope string_scope.
  Local Open Scope list_scope.
  Local Open Scope uint63_scope.
  Definition deck bytes n :=
    let empty := PArray.make 0 0 in Format.Witness bytes n empty empty empty empty.
  Definition lines (w:witness) :=
    let step '(i,line,ls) :=
      let c := byte (raw w) i in
      if c =? 10 then (i+1,[],(rev_append line [])::ls) else (i+1,c::line,ls) in
    match to_Z (size w) with
    | Z.pos p => let '(_,_,ls) := Resolution.loop step p (0,[],[]) in rev_append ls []
    | _ => []
    end.
  Definition encoded ls := map (fun line => line ++ nl) ls.
  Definition exact_file w :=
    let n := size w in
    (n <? 4294967296) && (PArray.length (raw w) =? (n+6)/7) &&
    Exact.end_at w (fold_left (Exact.scan w) (encoded (lines w)) (Some 0)).
  Lemma faithful w : exact_file w = true ->
    Exact.spells w 0 (List.concat (encoded (lines w))) (size w).
  Proof.
    unfold exact_file. rewrite andb_true_iff, Exact.scan_concat. intros [_ E].
    apply Exact.scan_exact. unfold Exact.end_at in E.
    destruct (Exact.scan _ _ _) eqn:S; [|discriminate].
    now apply Uint63.eqb_spec in E; rewrite E.
  Qed.
  Definition tokens (l:text) : list text :=
    let step (c:int) (r:list text) :=
      match r with
      | [] => [[c]]
      | h::t => if c =? 32 then []::r else (c::h)::t
      end in
    fold_right step [[]] l.
  Record section := SectionOf { title : text; pins : list text; body : list text }.
  Definition parsing := option (list section * option section).
  Definition parse (s:parsing) (l:text) : parsing :=
    match s with
    | None => None
    | Some (prev,None) =>
      match l with
      | [] => s
      | c::_ =>
        if c =? 42 then s else
        match tokens l with
        | head::name::args => if equal head (ascii ".subckt")
                              then Some (prev,Some (SectionOf name args [])) else None
        | _ => None
        end
      end
    | Some (prev,Some sec) =>
      if equal l (ascii ".ends") then
        Some (SectionOf (title sec) (pins sec) (rev_append (body sec) []) :: prev,None)
      else match l with
      | [] => None
      | c::_ => if (c =? 88) || (c =? 43) then
          Some (prev,Some (SectionOf (title sec) (pins sec) (l::body sec)))
        else None
      end
    end.
  Definition sections w :=
    match fold_left parse (lines w) (Some ([],None)) with
    | Some (defs,None) => defs
    | _ => []
    end.
  Definition lower c := if (65 <=? c) && (c <=? 90) then c+32 else c.
  Definition ident_eq (a b:text) := equal (map lower a) (map lower b).
  Fixpoint distinct (names:list text) :=
    match names with
    | [] => true
    | x::xs => negb (existsb (ident_eq x) xs) && distinct xs
    end.
  Definition by_name defs (m:master) :=
    find (fun sec => equal (cellname m) (title sec)) defs.
  Definition vss := ascii "VGND".
  Definition vdd := ascii "VPWR".
  Definition vnb := ascii "VNB".
  Definition vpb := ascii "VPB".
  Definition rails := [vss;vdd].
  Definition supplies (m:master) := if bodypins m then [vss;vnb;vpb;vdd] else rails.
  Fixpoint agrees (a b:list text) :=
    match a,b with
    | [],[] => true
    | x::xs,y::ys => equal x y && agrees xs ys
    | _,_ => false
    end.
  Fixpoint index (names:list text) (x:text) :=
    match names with
    | [] => None
    | y::ys => if equal y x then Some O else option_map S (index ys x)
    end.
  Definition add_node (names:list text) (x:text) :=
    if existsb (equal x) names then names else names ++ [x].
  Definition internal (t:text) :=
    match t with
    | a::b::cs => (a =? 97) && (b =? 95) && (last cs 0 =? 35) &&
                  forallb (fun c => ((48 <=? c) && (c <=? 57)) || (c =? 95) || (c =? 35)) cs
    | _ => false
    end.
  Definition tie (sec:section) := equal (title sec) (ascii "sky130_fd_sc_hd__conb_1").
  Definition outputs m sec :=
    if tie sec then [ascii "HI";ascii "LO"] else
    skipn (List.length (inputs m) + List.length (supplies m))%nat (pins sec).
  Definition letters (sec:section) m := rails ++ inputs m ++ outputs m sec.
  Definition header m sec :=
    let outs := outputs m sec in
    agrees (pins sec) (inputs m ++ supplies m ++ outs) &&
    distinct (pins sec) &&
    (match outs with
     | [] => equal (output m) []
     | [x] => equal (output m) x || equal (output m) []
     | _ => tie sec && existsb (equal (output m)) outs
     end).

  Inductive family := Nmos | Pmos | SpecialN | Poly | Protection.
  Record part := Part { model : family; sw : Switch.device; wnm : int; lnm : int }.
  Definition geometry_width w :=
    if equal w (ascii "w=360000u") then 360 else
    if equal w (ascii "w=420000u") then 420 else
    if equal w (ascii "w=550000u") then 550 else
    if equal w (ascii "w=640000u") then 640 else
    if equal w (ascii "w=650000u") then 650 else
    if equal w (ascii "w=700000u") then 700 else
    if equal w (ascii "w=750000u") then 750 else
    if equal w (ascii "w=870000u") then 870 else
    if equal w (ascii "w=1e+06u") then 1000 else 0.
  Definition geometry_length l :=
    if equal l (ascii "l=150000u") then 150 else
    if equal l (ascii "l=250000u") then 250 else
    if equal l (ascii "l=590000u") then 590 else 0.
  Definition dimensions w l :=
    let x := geometry_width w in let y := geometry_length l in
    if (x =? 0) || (y =? 0) then None else Some (x,y).
  Definition fet x g y body cls w l :=
    match dimensions w l with
    | None => None
    | Some (width,len) =>
      let make k b := Some (Part k (Switch.Link x y (Switch.Mos g b)) width len) in
      if equal body vpb && equal cls (ascii "sky130_fd_pr__pfet_01v8_hvt") then make Pmos false
      else if equal body vnb && equal cls (ascii "sky130_fd_pr__nfet_01v8") then make Nmos true
      else if equal body vnb && equal cls (ascii "sky130_fd_pr__special_nfet_01v8")
           then make SpecialN true else None
    end.
  Definition digits (cs:text) :=
    match cs with
    | [] => false
    | _ => forallb (fun c => (48 <=? c) && (c <=? 57)) cs
    end.
  Definition id (pre cs:text) :=
    equal (firstn (List.length pre) cs) pre && digits (skipn (List.length pre) cs).
  Definition terminals (row:list text) :=
    match row with
    | [_;d;g;s;_;_;_;_] => [d;g;s]
    | [_;d;s;_;_;_] => if equal d vnb then [s] else [d;s]
    | _ => []
    end.
  Definition number names v := index names v.
  Definition device names (row:list text) :=
    match row with
    | [label;d;g;s;body;cls;w;l] =>
      if id (ascii "X") label then
        match number names d, number names g, number names s with
        | Some x, Some c, Some y => fet x c y body cls w l
        | _,_,_ => None
        end
      else None
    | [label;d;s;cls;w;l] =>
      if id (ascii "XR") label && equal cls (ascii "sky130_fd_pr__res_generic_po") &&
        equal w (ascii "w=480000u") && equal l (ascii "l=45000u") then
        match number names d,number names s with
        | Some x,Some y => Some (Part Poly (Switch.Link x y Switch.Resistive) 480 45)
        | _,_ => None
        end
      else if id (ascii "XD") label && equal d vnb && equal s (ascii "DIODE") &&
        equal cls (ascii "sky130_fd_pr__diode_pw2nd_05v5") &&
        equal w (ascii "perim=2.64e+06") && equal l (ascii "area=4.347e+11")
      then match number names s with
        | Some i => Some (Part Protection (Switch.Link O i Switch.Reverse) 0 0)
        | None => None
        end
      else None
    | _ => None
    end.
  Definition disconnected n (d:Switch.device) :=
    let ok i := Nat.ltb i 2 || Nat.leb (2+n) i in
    match Switch.control d with
    | Switch.Reverse => true
    | _ => ok (Switch.a d) && ok (Switch.b d)
    end.
  Fixpoint collect {A:Type} (xs:list (option A)) : option (list A) :=
    match xs with
    | [] => Some []
    | Some a::xs => option_map (cons a) (collect xs)
    | _ => None
    end.
  Record modelled := Modelled { names : list text; design : list part; port : nat }.
  Definition network (c:modelled) :=
    Switch.Net (List.length (names c)) (map sw (design c)).
  Definition decode m sec :=
    let rows := map tokens (body sec) in
    let args := letters sec m in
    let ns := fold_left add_node (flat_map terminals rows) args in
    let out := if equal (output m) [] then Some O else number ns (output m) in
    if header m sec && distinct (map (fun row => hd [] row) rows) &&
      distinct ns && forallb internal (skipn (List.length args) ns) then
      match collect (map (device ns) rows),out with
      | Some ds, Some i =>
        if forallb (fun x => disconnected (List.length (inputs m)) (sw x)) ds
        then Some (Modelled ns ds i) else None
      | _,_ => None
      end
    else None.
  Definition resolve defs m :=
    match by_name defs m with Some sec => decode m sec | None => None end.
End Spice.
