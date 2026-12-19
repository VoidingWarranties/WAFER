(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export DevicesFromMask.
From Coq Require Import List Bool ZArith Permutation.
Import ListNotations Contact GdsElement LeafGeometry LeafWire DevicesFromMask.

Module LeafSummary.
  Local Open Scope uint63_scope.
  Record realization := Realized {
    span : GdsStream.span;
    schematic : Spice.section;
    masks : drawing;
    contract : Spice.modelled;
    metal : list piece;
    silicon : Spice.modelled
  }.
  Definition derive file refs defs m data :=
    match GdsStream.at_name (Format.cellname m) refs, Spice.by_name defs m with
    | Some a, Some b =>
      match LeafGeometry.read file a,Spice.decode m b with
      | Some r,Some c =>
        let ps := assign r data in
        match extract ps r with
        | Some ds => Some (Realized a b r c ps (Spice.Modelled (Spice.names c) ds (Spice.port c)))
        | None => None
        end
      | _,_ => None
      end
    | _,_ => None
    end.
  Definition limited w margin b :=
    (bias <=? left b) && (right b <=? bias+w) &&
    (bias-margin <=? bottom b) && (top b <=? bias+2720+margin).
  Definition inset w b :=
    (bias <? left b) && (right b <? bias+w) &&
    (bias+85 <? bottom b) && (top b <? bias+2720-85).
  Definition extent r :=
    let w := cell_width r in
    forallb (limited w 85) (li r ++ mcon r) &&
    forallb (limited w 240) (met1 r) &&
    forallb (inset w) (licon r).
  Definition known m data v :=
    let c := contract v in let r := masks v in let ps := metal v in
    LeafGeometry.valid r && extent r && wires data c ps &&
    interface m (schematic v) c r ps && contacts r ps &&
    match_parts (Spice.design (silicon v)) (Spice.design c) &&
    DeviceContracts.check_one m (silicon v).
  Definition accepts file refs defs m data :=
    match derive file refs defs m data with
    | Some v => known m data v
    | None => false
    end.
  Definition public p := 2 <=? low p.
  Definition surface v := filter public (metal v).
  Definition reachable v :=
    forall R, Connectivity.interpretation R ->
    forall p q, In p (surface v) -> In q (surface v) ->
      (Connectivity.path (metal v) R p q <-> terminal p = terminal q).
  Definition realizes m v :=
    LeafGeometry.valid (masks v) = true /\ extent (masks v) = true /\
    interface m (schematic v) (contract v) (masks v) (metal v) = true /\
    contacts (masks v) (metal v) = true /\
    Connectivity.equivalent (metal v) /\ reachable v /\
    (exists ds, Permutation (Spice.design (contract v)) ds /\
        Forall2 corresponding (Spice.design (silicon v)) ds) /\
    DeviceContracts.models m (silicon v).
  Lemma active data c ps p : wires data c ps = true -> In p ps -> terminal p <> 0.
  Proof.
    unfold wires. rewrite !andb_true_iff. intros [[_ H] _] I.
    rewrite forallb_forall in H. specialize (H p I). rewrite andb_true_iff in H.
    destruct H as [L _]. intro E. now rewrite E in L.
  Qed.
  Lemma terminal_summary v data : wires data (contract v) (metal v) = true -> reachable v.
  Proof.
    intros H R I p q P Q. unfold surface in P,Q.
    apply filter_In in P as [P _]. apply filter_In in Q as [Q _].
    exact (proj2 (graph _ _ _ H R I) _ _ P Q (active _ _ _ _ H P) (active _ _ _ _ H Q)).
  Qed.
  Theorem sound file refs defs m data :
    accepts file refs defs m data = true ->
    exists v, derive file refs defs m data = Some v /\ realizes m v.
  Proof.
    unfold accepts. destruct (derive _ _ _ _ _) as [v|]; [|discriminate].
    unfold known. rewrite !andb_true_iff. intros [[[[[[G E] W] P] A] M] D].
    exists v. split; [reflexivity|]. split; [exact G|]. split; [exact E|].
    split; [exact P|]. split; [exact A|]. split; [exact (graph _ _ _ W)|].
    split; [exact (terminal_summary _ _ W)|].
    split; [exact (bijection _ _ M)|exact (DeviceContracts.sound _ _ D)].
  Qed.
  Record view := View { usage : Format.master; width : int; taps : bool;
                        driver : int; geometry : list piece }.
  Definition alias := View Format.alias 0 false 0 [].
  Definition abstract m v :=
    View m (cell_width (masks v)) (tap_pair (masks v))
      (Cut.code (Spice.port (silicon v))) (surface v).
  Definition prepared file refs defs m data :=
    option_map (abstract m) (derive file refs defs m data).
  Definition views file refs defs ms ds :=
    Spice.collect (map (fun '(m,data) => prepared file refs defs m data) (List.combine ms ds)).
  Fixpoint library file refs defs ms ds :=
    match ms,ds with
    | [],[] => true
    | m::ms,d::ds => accepts file refs defs m d && library file refs defs ms ds
    | _,_ => false
    end.
  Definition represents file refs defs m view :=
    exists d v, derive file refs defs m d = Some v /\ realizes m v /\ view = abstract m v.
  Theorem library_sound file refs defs ms ds : library file refs defs ms ds = true ->
    exists vs, views file refs defs ms ds = Some vs /\
      Forall2 (represents file refs defs) ms vs.
  Proof.
    revert ds. induction ms as [|m ms IH]; intros [|d ds] H; try discriminate.
    - exists []. split; [reflexivity|constructor].
    - cbn [library] in H. apply andb_true_iff in H as [P R].
      destruct (sound _ _ _ _ _ P) as [v [D V]].
      destruct (IH ds R) as [vs [E F]]. exists (abstract m v::vs). split.
      + unfold views in *. cbn [List.combine map Spice.collect]. unfold prepared at 1.
        now rewrite D,E.
      + constructor; [now exists d,v|exact F].
  Qed.
End LeafSummary.
