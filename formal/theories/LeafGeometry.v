(* SPDX-License-Identifier: Apache-2.0 *)
(* SKY130 HD master geometry. Coordinates use the local GDS bias.
   The extraction retains both routing layers, contacts and internal
   conductor shapes. The top level has no polygons below LI. *)
From WAFER Require Export Clip.
From Coq Require Import List ZArith Bool.
Import ListNotations Contact GdsElement Clip.
Module LeafGeometry.
  Local Open Scope uint63_scope.
  Record face := Shape { layer : int; purpose : int; outline : box }.
  Record label := Text { level : int; key : int; xy : point; spelling : Format.text }.
  Record drawing := Layers { art : list face; texts : list label }.
  Definition blank := Layers [] [].
  Definition legal l d :=
    if l =? 64 then (d =? 20) || (d =? 16) else
    if l =? 65 then (d =? 20) || (d =? 44) else
    if l =? 66 then (d =? 20) || (d =? 44) || (d =? 15) else
    if l =? 67 then (d =? 20) || (d =? 44) || (d =? 16) else
    if l =? 68 then (d =? 20) || (d =? 16) else
    if l =? 81 then (d =? 4) || (d =? 23) else
    if l =? 78 then d =? 44 else if l =? 93 then d =? 44 else
    if l =? 94 then d =? 20 else if l =? 95 then d =? 20 else
    if l =? 122 then d =? 16 else (l =? 236) && (d =? 0).
  Definition paint r l d (rs:option (list box)) :=
    match rs with
    | None => None
    | Some bs => if legal l d && forallb live bs then
         Some (Layers (rev_append (map (Shape l d) bs) (art r)) (texts r))
       else None
    end.
  Definition collect r e :=
    match e with
    | Boundary l d pts => paint r l d (Manhattan.polygon pts)
    | Track l d w p q => if ((l =? 67) || (l =? 68)) && (d =? 20)
                         then paint r l d (Manhattan.track w p q) else None
    | Label l d p name =>
      if ((l =? 67) || (l =? 68)) && (d =? 5) ||
         (l =? 64) && ((d =? 5) || (d =? 59)) || (l =? 83) && (d =? 44)
      then Some (Layers (art r) (Text l d p name::texts r)) else None
    | Instance _ _ _ _ _ => None
    end.
  Definition read f c := GdsElement.run f collect c blank.
  Definition layer_at r l d :=
    fold_left (fun xs p =>
      if (layer p =? l) && (purpose p =? d) then outline p::xs else xs) (art r) [].
  Definition cell_width r :=
    match layer_at r 81 4 with
    | [b] => if (left b =? bias) && (bottom b =? bias) &&
           (top b =? bias+2720) && (bias <? right b) &&
           ((right b-bias) mod 460 =? 0) && (right b-bias <=? 32768)
       then right b-bias else 0
    | _ => 0
    end.
  Definition active r := layer_at r 65 20.
  Definition tap r := layer_at r 65 44.
  Definition poly r := layer_at r 66 20.
  Definition resistors r := layer_at r 66 15.
  Definition diodes r := layer_at r 81 23.
  Definition nwell r := layer_at r 64 20.
  Definition nplus r := layer_at r 93 44.
  Definition pplus r := layer_at r 94 20.
  Definition hvt r := layer_at r 78 44.
  Definition npc r := layer_at r 95 20.
  Definition li r := layer_at r 67 20.
  Definition met1 r := layer_at r 68 20.
  Definition licon r := layer_at r 66 44.
  Definition mcon r := layer_at r 67 44.
  Definition channels r := coalesce (intersection (active r) (poly r)).
  Definition diffusion r := subtract (active r) (channels r) ++ tap r.
  Definition gates r := subtract (poly r) (resistors r).
  Definition conductors r :=
    let plane i j xs := map (fun b => Metal b i j 0 0) xs in
    plane 0 0 (diffusion r) ++ plane 1 1 (gates r) ++
    plane 2 2 (li r) ++ plane 3 3 (met1 r) ++
    plane 0 2 (licon r) ++ plane 2 3 (mcon r).
  Definition well_coverage r :=
    let w := cell_width r in
    match nwell r with
    | [b] => (left b =? bias-190) && (right b =? bias+w+190) &&
             (bottom b =? bias+1305) && (top b =? bias+2910)
    | _ => false
    end.
  Definition bulk r b :=
    (contained [b] (nwell r) && contained [b] (pplus r) &&
     contained [b] (hvt r) && disjoint [b] (nplus r)) ||
    (disjoint [b] (nwell r) && contained [b] (nplus r) &&
     disjoint [b] (hvt r) && disjoint [b] (pplus r)).
  Definition landing r c :=
    (contained [c] (gates r) && disjoint [c] (active r ++ tap r) &&
     contained [c] (npc r)) ||
    (contained [c] (diffusion r) && disjoint [c] (poly r)).
  Definition bounded w b :=
    (bias <? left b) && (right b <? w+bias) &&
    (bias <? bottom b) && (top b <? bias+2720).
  Definition valid r :=
    let w := cell_width r in
    (0 <? w) && well_coverage r && forallb (bulk r) (active r) &&
    forallb (bounded w) (active r ++ tap r ++ poly r ++ licon r) &&
    contained (licon r) (li r) && forallb (landing r) (licon r) &&
    contained (mcon r) (li r) && contained (mcon r) (met1 r) &&
    contained (layer_at r 67 16) (li r) &&
    contained (layer_at r 68 16) (met1 r) &&
    contained (resistors r) (poly r) &&
    disjoint (resistors r) (active r) && disjoint (tap r) (active r ++ poly r).
  Theorem cut r x y :
    pixel x y (channels r) = (pixel x y (active r) && pixel x y (poly r)) /\
    pixel x y (diffusion r) =
      ((pixel x y (active r) && negb (pixel x y (poly r))) || pixel x y (tap r)) /\
    pixel x y (gates r) = (pixel x y (poly r) && negb (pixel x y (resistors r))).
  Proof.
    unfold diffusion,channels,gates. rewrite union,!subtract_ok,coalesce_ok,intersection_ok.
    now destruct (pixel x y (active r)), (pixel x y (poly r)).
  Qed.
  Theorem contact_above r x y : valid r = true ->
    (pixel x y (licon r) = true -> pixel x y (li r) = true) /\
    (pixel x y (mcon r) = true -> pixel x y (li r) = true /\ pixel x y (met1 r) = true).
  Proof.
    unfold valid. rewrite !andb_true_iff.
    intros [[[[[[[[[[[[_ _] _] _] L] _] M] A] _] _] _] _] _].
    split; [exact (contained_ok _ _ L _ _)|]. intro H.
    split; [exact (contained_ok _ _ M _ _ H)|exact (contained_ok _ _ A _ _ H)].
  Qed.
End LeafGeometry.
