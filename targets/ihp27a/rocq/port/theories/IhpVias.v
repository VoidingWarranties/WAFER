(* SPDX-License-Identifier: Apache-2.0 *)
(* IHP routing vias are GDS structures. Check their complete bodies
   before translating the metal landings and cuts of every reference. *)
From WAFER Require Export Pads.
From Coq Require Import List String Bool ZArith.
Import ListNotations GdsElement Contact.
Module IhpVias.
  Local Open Scope string_scope.
  Local Open Scope list_scope.
  Local Open Scope uint63_scope.
  Definition mask := (int * box)%type.
  Definition pattern := (Format.text * list mask)%type.
  Definition rectangle (l:int) x w h := (l, Box (x-w) (bias-h) (x+w) (bias+h)).
  Definition centered l := rectangle l bias.
  Definition cut l x := rectangle l x 95 95.
  Definition bank l := map (cut l) [bias-820;bias-410;bias;bias+410;bias+820].
  Definition patterns : list pattern :=
    [(Format.ascii "VIA_Via1_XY", [centered 8 145 105;centered 10 100 145;cut 19 bias]);
     (Format.ascii "VIA_Via1_YY", [centered 8 105 145;centered 10 100 145;cut 19 bias]);
     (Format.ascii "VIA_Via2_YX", [centered 10 105 145;centered 30 145 100;cut 29 bias]);
     (Format.ascii "VIA_Via3_XY", [centered 30 145 105;centered 50 100 145;cut 49 bias]);
     (Format.ascii "VIA_via1_2_2100_440_1_5_410_410",
       centered 8 965 220 :: centered 10 920 145 :: bank 19);
     (Format.ascii "VIA_via2_3_2100_440_1_5_410_410",
       centered 10 920 145 :: centered 30 965 100 :: bank 29);
     (Format.ascii "VIA_via3_4_2100_440_1_5_410_410",
       centered 30 965 100 :: centered 50 1050 145 :: bank 49)].
  Definition lookup name := find (fun p => Format.equal name (fst p)) patterns.
  Definition consume (expected:list mask) e :=
    match expected,e with
    | (l,b)::tail, Boundary layer purpose pts =>
      if (l =? layer) && (purpose =? 0) then
        match Manhattan.polygon pts with
        | Some [r] => if Pads.equal b r then Some tail else None
        | _ => None
        end
      else None
    | _,_ => None
    end.
  Definition checked f cs (p:pattern) :=
    match GdsStream.at_name (fst p) cs with
    | Some c =>
      match run f consume c (snd p) with Some [] => true | _ => false end
    | None => false
    end.
  Definition check f cs := forallb (checked f cs) patterns.
  Theorem shapes f cs name p : check f cs = true -> lookup name = Some p ->
    exists c, GdsStream.at_name (fst p) cs = Some c /\
      sequence f consume (GdsStream.content c) (snd p) (GdsStream.stop c-4) [].
  Proof.
    intros H E. apply find_some in E as [I _].
    specialize (proj1 (forallb_forall _ _) H p I) as C. unfold checked in C.
    destruct (GdsStream.at_name _ _) as [c|] eqn:N; [|discriminate].
    destruct (run _ _ _ _) as [[|b bs]|] eqn:R; try discriminate.
    exists c. split; [reflexivity|]. exact (parse_complete _ _ _ _ _ R).
  Qed.
  Definition layer l :=
    if l =? 8 then 3 else if l =? 10 then 4 else if l =? 30 then 5 else 6.
  Definition metal l := (l =? 8) || (l =? 10) || (l =? 30) || (l =? 50).
  Definition landing l := if l =? 19 then 3 else if l =? 29 then 4 else 5.
  Definition translate (xy:point) (m:mask) :=
    let l := fst m in let b := Sites.transform (Sites.Put false false xy) (snd m) in
    if metal l then Metal b (layer l) (layer l) 0 0
    else Metal b (landing l) (landing l+1) 0 0.
End IhpVias.
