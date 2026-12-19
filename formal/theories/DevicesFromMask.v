(* SPDX-License-Identifier: Apache-2.0 *)
(* Device extraction for the accepted HD geometry. The gate area and
   both complete faces of a channel must belong to single physical
   components. Directions of source and drain are immaterial for
   ideal bidirectional switches. *)
From Sable Require Export LeafWire.
From Coq Require Import List Bool ZArith PeanoNat Permutation.
Import ListNotations Contact LeafGeometry Clip LeafWire.
Module DevicesFromMask.
  Local Open Scope uint63_scope.
  Record electrode := Probe { plane : int; region : box }.
  Record physical := Found {
    kind : Spice.family; w : int; l : int;
    plus : electrode; minus : electrode; gate : option electrode
  }.
  Definition mos r b :=
    let x := left b in let u := right b in let y := bottom b in let v := top b in
    let family := if contained [b] (nwell r) then Spice.Pmos
                  else if v-y <? 420 then Spice.SpecialN else Spice.Nmos in
    Found family (v-y) (u-x)
      (Probe 0 (Box (x-1) y x v)) (Probe 0 (Box u y (u+1) v))
      (Some (Probe 1 b)).
  Definition resistor b :=
    let x := left b in let u := right b in let y := bottom b in let v := top b in
    Found Spice.Poly (u-x) (v-y)
      (Probe 1 (Box x (y-1) u y)) (Probe 1 (Box x v u (v+1))) None.
  Definition diode r b :=
    Found Spice.Protection 0 0
      (Probe 3 (rail (cell_width r) GdsElement.bias)) (Probe 0 b) None.
  Definition devices r :=
    map (mos r) (channels r) ++ map resistor (resistors r) ++ map (diode r) (diodes r).
  Definition protection r b :=
    (right b - left b =? 630) && (top b - bottom b =? 690) &&
    contained [b] (active r) && disjoint [b] (nwell r ++ poly r).
  Definition at_probe ps t := prober ps (plane t) (region t).
  Definition part ps d :=
    match at_probe ps (plus d), at_probe ps (minus d) with
    | Some a,Some b =>
      let make k := Some (Spice.Part (kind d) (Switch.Link a b k) (w d) (l d)) in
      match kind d,gate d with
      | Spice.Poly,None => make Switch.Resistive
      | Spice.Protection,None => if Nat.eqb a O then make Switch.Reverse else None
      | Spice.Pmos,Some t | Spice.Nmos,Some t | Spice.SpecialN,Some t =>
        match at_probe ps t with
        | Some g => make (Switch.Mos g (match kind d with Spice.Pmos => false | _ => true end))
        | None => None
        end
      | _,_ => None
      end
    | _,_ => None
    end.
  Definition extract ps r :=
    if forallb (protection r) (diodes r)
    then Spice.collect (map (part ps) (devices r)) else None.
  Definition same_kind a b :=
    match a,b with
    | Spice.Poly,Spice.Poly | Spice.Protection,Spice.Protection |
      Spice.Pmos,Spice.Pmos | Spice.Nmos,Spice.Nmos | Spice.SpecialN,Spice.SpecialN => true
    | _,_ => false
    end.
  Definition same_control a b :=
    match a,b with
    | Switch.Mos g p,Switch.Mos h q => Nat.eqb g h && Bool.eqb p q
    | Switch.Resistive,Switch.Resistive | Switch.Reverse,Switch.Reverse => true
    | _,_ => false
    end.
  Definition same p q :=
    let a := Spice.sw p in let b := Spice.sw q in
    same_kind (Spice.model p) (Spice.model q) &&
    (Spice.wnm p =? Spice.wnm q) && (Spice.lnm p =? Spice.lnm q) &&
    same_control (Switch.control a) (Switch.control b) &&
    ((Nat.eqb (Switch.a a) (Switch.a b) && Nat.eqb (Switch.b a) (Switch.b b)) ||
     match Switch.control a with
     | Switch.Reverse => false
     | _ => Nat.eqb (Switch.a a) (Switch.b b) && Nat.eqb (Switch.b a) (Switch.a b)
     end).
  Fixpoint remove p xs :=
    match xs with
    | [] => None
    | x::xs => if same p x then Some xs else option_map (cons x) (remove p xs)
    end.
  Fixpoint match_parts xs ys :=
    match xs with
    | [] => empty ys
    | x::xs => match remove x ys with
               | None => false
               | Some rest => match_parts xs rest
               end
    end.
  Definition corresponding p q :=
    let a := Spice.sw p in let b := Spice.sw q in
    Spice.model p = Spice.model q /\ Spice.wnm p = Spice.wnm q /\
    Spice.lnm p = Spice.lnm q /\ Switch.control a = Switch.control b /\
    ((Switch.a a = Switch.a b /\ Switch.b a = Switch.b b) \/
     (Switch.control a <> Switch.Reverse /\
      Switch.a a = Switch.b b /\ Switch.b a = Switch.a b)).
  Lemma same_ok p q : same p q = true -> corresponding p q.
  Proof.
    unfold same,corresponding. rewrite !andb_true_iff,!Uint63.eqb_spec,orb_true_iff.
    intros [[[[K W] L] C] E].
    split; [destruct (Spice.model p),(Spice.model q); now try discriminate|].
    split; [exact W|]. split; [exact L|]. split.
    - destruct (Switch.control (Spice.sw p)) as [g a| |],
               (Switch.control (Spice.sw q)) as [h b| |]; try discriminate; try reflexivity.
      cbn [same_control] in C. apply andb_true_iff in C as [A B].
      apply Nat.eqb_eq in A. subst h. now destruct a,b; try discriminate.
    - destruct E as [E|E].
      + left. now rewrite ?andb_true_iff,!Nat.eqb_eq in E.
      + right. destruct (Switch.control (Spice.sw p)); try discriminate;
          split; try discriminate; now rewrite andb_true_iff,!Nat.eqb_eq in E.
  Qed.
  Lemma remove_ok p ys zs : remove p ys = Some zs ->
    exists q, corresponding p q /\ Permutation ys (q::zs).
  Proof.
    revert zs. induction ys as [|y ys IH]; intros zs H; [discriminate|].
    cbn [remove] in H. destruct (same p y) eqn:E.
    - injection H as <-. exists y. split; [now apply same_ok|reflexivity].
    - destruct (remove p ys) as [rest|]; [|discriminate]. injection H as <-.
      destruct (IH rest eq_refl) as [q [Q P]]. exists q. split; [exact Q|].
      transitivity (y::q::rest); [now constructor|apply perm_swap].
  Qed.
  Theorem bijection xs ys : match_parts xs ys = true ->
    exists zs, Permutation ys zs /\ Forall2 corresponding xs zs.
  Proof.
    revert ys. induction xs as [|x xs IH]; intros ys H.
    - destruct ys; [exists []; split; constructor|discriminate].
    - cbn [match_parts] in H. destruct (remove x ys) as [rest|] eqn:E; [|discriminate].
      destruct (remove_ok _ _ _ E) as [q [Q P]].
      destruct (IH _ H) as [zs [Z F]]. exists (q::zs). split; [|now constructor].
      transitivity (q::rest); [exact P|now constructor].
  Qed.
End DevicesFromMask.
