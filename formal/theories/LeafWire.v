(* SPDX-License-Identifier: Apache-2.0 *)
(* Assign a physical component to each local SPICE node. A proposed
   assignment is checked on the entire metal graph, independently of
   device recognition and of the top-level routing. *)
From Sable Require Export LeafGeometry Connectivity DeviceContracts.
From Coq Require Import ZArith List Bool PeanoNat.
Import ListNotations Contact LeafGeometry Clip.
Module LeafWire.
  Local Open Scope uint63_scope.
  Definition mark (u:marked) :=
    let p := area u in Metal (bounds p) (low p) (high p) 0 (Contact.label u).
  Definition assign (r:drawing) (data:Format.words) :=
    map mark (Connectivity.annotate data (conductors r)).
  Definition plane l p := (low p =? l) && (high p =? l).
  Definition painted ps l k :=
    map bounds (filter (fun p => plane l p && (terminal p =? k)) ps).
  Definition prober ps l r :=
    let test p := plane l p && Manhattan.ink (left r) (bottom r) (bounds p) in
    match find test ps with
    | Some p =>
      let k := terminal p in
      if live r && (0 <? k) && contained [r] (painted ps l k) then
        Some (Z.to_nat (to_Z (k-1)))
      else None
    | None => None
    end.
  Definition fills ps l node r := contained [r] (painted ps l (1+Cut.code node)).
  Theorem uniform ps l r n : prober ps l r = Some n ->
    exists k, n = Z.to_nat (to_Z (k-1)) /\ (0 <? k) = true /\
      forall x y, Manhattan.ink x y r = true -> pixel x y (painted ps l k) = true.
  Proof.
    unfold prober. destruct (find _ _) as [p|]; [|discriminate].
    destruct (_ && _ && _) eqn:E; [|discriminate]. injection 1 as <-.
    exists (terminal p). rewrite !andb_true_iff in E. destruct E as [[_ L] V].
    split; [reflexivity|]. split; [exact L|].
    intros x y H. apply (contained_ok _ _ V). now rewrite singleton.
  Qed.
  Definition unit_box (xy:GdsElement.point) :=
    let '(x,y) := xy in Box x y (x+1) (y+1).
  Definition index ps l b ns name :=
    match Spice.index ns name, prober ps l b with
    | Some expected,Some actual => Nat.eqb expected actual
    | _,_ => false
    end.
  Definition signal t := (level t =? 67) || (level t =? 68).
  Definition known ps ns t :=
    if signal t then index ps (level t-65) (unit_box (xy t)) ns (spelling t) else
    if level t =? 64 then
      if key t =? 5 then Format.equal (spelling t) Spice.vpb &&
                         (snd (xy t) =? GdsElement.bias+2720)
      else Format.equal (spelling t) Spice.vnb &&
           (GdsElement.bias-85 <=? snd (xy t)) && (snd (xy t) <=? GdsElement.bias+85)
    else (level t =? 83) && (key t =? 44).
  Definition labelled ts n := existsb
    (fun t => signal t && Format.equal (spelling t) n) ts.
  Definition bodies ts := existsb (fun t => (level t =? 64) && (key t =? 5)) ts &&
                          existsb (fun t => (level t =? 64) && (key t =? 59)) ts.
  Definition rail w y :=
    Box GdsElement.bias (y-85) (GdsElement.bias+w) (y+85).
  Definition interface m sec c r ps :=
    let ts := texts r in let w := cell_width r in
    forallb (known ps (Spice.names c)) ts &&
    forallb (labelled ts) (Spice.letters sec m) &&
    Bool.eqb (bodies ts) (Format.bodypins m) &&
    fills ps 3 O (rail w GdsElement.bias) &&
    fills ps 3 (S O) (rail w (GdsElement.bias+2720)).
  Definition contacts r ps :=
    let check b :=
      if contained [b] (nwell r) then
        contained [b] (nplus r) && disjoint [b] (pplus r) && fills ps 0 (S O) b
      else disjoint [b] (nwell r) && contained [b] (pplus r) &&
           disjoint [b] (nplus r) && fills ps 0 O b in
    forallb check (tap r).
  Definition tap_pair r :=
    existsb (fun b => contained [b] (nwell r)) (tap r) &&
    existsb (fun b => disjoint [b] (nwell r)) (tap r).
  Definition wires data c ps :=
    let n := Cut.code (List.length (Spice.names c)) in
    (n <? 32) && forallb (fun p => (0 <? terminal p) && (terminal p <=? n)) ps &&
      Connectivity.check 6 0 8192 32 data ps.
  Theorem graph data c ps : wires data c ps = true -> Connectivity.equivalent ps.
  Proof.
    unfold wires. rewrite andb_true_iff. intros [_ E]. exact (Connectivity.sound _ _ _ _ _ _ E).
  Qed.
End LeafWire.
