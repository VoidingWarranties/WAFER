(* SPDX-License-Identifier: Apache-2.0 *)
(* Bind each activated network and every macro terminal to a particular
   piece of the scene read from the final macro GDS stream. *)
From WAFER Require Export Potential InstanceName PlacementTrace LayoutInstance PinMap.
From Coq Require Import List Bool ZArith Uint63 Lia.
Import ListNotations Contact Connectivity.
Module RouteScene.
  Import LayoutInstance PlanRows RouteSeal InstanceName.
  Local Open Scope uint63_scope.
  Record floor:=Floor {leaves:list GdsStream.span; main:GdsStream.span;
    nets:NetNames.table; state:Assembly.state}.
  Definition metal b:=Assembly.scene (nets b) (state b).
  Definition first b:=GdsStream.content (main b).
  Definition last b:=GdsStream.stop (main b)-4.
  Definition copy b:=forall c,In c (leaves b) -> exists d,
    GdsStream.at_name (GdsStream.name c) CellLibrary.masters=Some d /\
    GdsStream.body macro c=GdsStream.body CellLibrary.file d.
  Definition read b:=
    GdsStream.scan true macro=Some (leaves b,Some (main b)) /\
    GdsStream.unique (leaves b)=true /\ copy b /\
    loaded (leaves b) (nets b) /\
    GdsElement.sequence macro (Assembly.consume (nets b)) (first b)
      (Assembly.initial (nets b)) (last b) (state b) /\
    Assembly.ready (nets b) (leaves b) (state b)=true /\ equivalent (metal b).
  Local Opaque macro plan PowerModel.description CellLibrary.table CellLibrary.masters
    CellLibrary.file LibraryIndex.view_at SkyCells.lib.
  Theorem layout:exists b,read b.
  Proof.
    destruct hierarchical_lvs as [cs [m [t [s [A [U [C [L [_ [S [R E]]]]]]]]]]].
    exists (Floor cs m t s). exact (conj A (conj U (conj C (conj L (conj S (conj R E)))))).
  Qed.
  Definition placed b r a:=
    let t:=nets b in let v:=LibraryIndex.view_at (Format.tag r) in
    exists lo hi k,
    (to_Z (first b)<=to_Z lo)%Z /\ (to_Z hi<=to_Z (last b))%Z /\
    GdsElement.read macro lo=Some (hi,GdsElement.Instance (Format.cellname (master_of r))
      k (Sites.mirror_x a) (Sites.mirror_y a) (Sites.pivot a)) /\
    NetNames.instance t (Format.cellname (master_of r)) k=Some (r,v) /\
    incl (NetNames.expose t r v a) (metal b).
  Definition named b i p:=(i <? 120000)=true /\ In p (metal b) /\
    terminal p=NetNames.wire (nets b) i.
  Section Floorplan.
    Context (b:floor) (B:read b).
    Lemma table:loaded (leaves b) (nets b).
    Proof. exact (proj1 (proj2 (proj2 (proj2 B)))). Qed.
    Lemma directory:RouteSeal.directory (nets b).
    Proof. exact (projected _ _ table). Qed.
    Lemma ready:Assembly.ready (nets b) (leaves b) (state b)=true.
    Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 B)))))). Qed.
    Lemma graph:equivalent (metal b).
    Proof. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 B)))))). Qed.
    Theorem location r:In r plan -> (Format.tag r=?0)=false -> exists a,placed b r a.
    Proof.
      intros I N. destruct (RouteSeal.placed _ _ directory I N) as [J E].
      assert (K:(Format.tag (PArray.get (NetNames.cells (nets b)) (Format.name r))=?0)=false).
      { rewrite E. exact N. }
      pose proof (PlacementTrace.coverage _ _ _ ready _ J K) as H.
      pose proof (proj1 (proj2 (proj2 (proj2 (proj2 B))))) as S.
      destruct (PlacementTrace.set_bit _ _ _ _ _ S _ H) as [lo [hi [e [X [Y [R A]]]]]].
      destruct A as [m [k [x [y [p [w [v [D [G [L F]]]]]]]]]].
      destruct (registered _ _ _ _ _ _ table G) as [Z [_ [_ [Q [M _]]]]].
      rewrite L,E in Z. subst w v m e. exists (Sites.Put x y p),lo,hi,k.
      split;[exact X|]. split;[exact Y|]. split;[exact R|]. split;[exact G|].
      apply incl_appr. exact F.
    Qed.
  End Floorplan.
  Definition terminal_pad b p:=Metal (Pads.footprint p) 6 6 0
    (NetNames.wire (nets b) (Pads.pin p)).
  Definition pin b i p:=
    In p Pads.expected /\ Pads.pin p=i /\ named b i (terminal_pad b p) /\
    let marks:=Assembly.pads (state b) in
    (exists l,In l (Assembly.labels marks) /\ Pads.is_label p l=true) /\
    In (Pads.footprint p) (Assembly.marks marks) /\
    forall x y,Manhattan.ink x y (Pads.footprint p)=true ->
      Clip.pixel x y (Assembly.met4 marks)=true.
  Definition mask b r v:=
    let m:=Format.cellname (master_of r) in
    exists c,In c (leaves b) /\ GdsStream.name c=m /\
      GdsStream.at_name m (leaves b)=Some c /\
      GdsStream.at_name m CellLibrary.masters=Some (LeafSummary.span v) /\
      GdsStream.body macro c=GdsStream.body CellLibrary.file (LeafSummary.span v) /\
      LeafGeometry.read CellLibrary.file (LeafSummary.span v)=Some (LeafSummary.masks v).
  Definition bound b r a leaf:=
    let v:=LibraryIndex.view_at (Format.tag r) in
    let at_pin:=NetNames.place (nets b) r v a in
    forall j i,PinMap.port (Format.item r) (Spice.port (LeafSummary.silicon leaf)) j i ->
      exists p,In p (LeafSummary.geometry v) /\ Contact.terminal p=PortRules.code j /\
        named b i (at_pin p).
  Definition internal b r a leaf:=
    let v:=LibraryIndex.view_at (Format.tag r) in
    let f:=NetNames.place (nets b) r v a in
    forall R,interpretation R -> forall p q,In p (LeafSummary.geometry v) ->
      In q (LeafSummary.geometry v) -> terminal (f p)<>0 ->
        (Contact.internal (f p) (f q)=true <-> path (LeafSummary.metal leaf) R p q).
  Lemma unique_span {A:Set} (x y:A):Some x=Some y -> x=y.
  Proof. now injection 1. Qed.
  Section Pins.
    Context (b:floor) (B:read b).
    Theorem pads i:(i <? 45)=true -> exists p,pin b i p.
    Proof.
      intro L. pose proof (proj1 (forallb_forall _ _) (proj2 Pads.template) _
        (RouteIndex.range i 45 L)) as E. cbv beta in E.
      apply existsb_exists in E as [p [P E]]. apply Uint63.eqb_spec in E.
      exists p. split;[exact P|]. split;[exact E|].
      split.
      - split.
        + apply Uint63.ltb_spec in L. apply Uint63.ltb_spec.
          exact (Z.lt_trans _ (to_Z 45) (to_Z 120000) L eq_refl).
        + split.
          * unfold metal,Assembly.scene. apply in_or_app. left.
            change (In (terminal_pad b p) (map (terminal_pad b) Pads.expected)).
            now apply in_map.
          * rewrite <-E. reflexivity.
      - pose proof (ready _ B) as R. unfold Assembly.ready in R.
        apply andb_true_iff in R as [_ R]. exact (Pads.coverage _ _ _ p R P).
    Qed.
  End Pins.
  Section Cells.
    Context (b:floor) (B:read b).
    Local Notation "'view' r" := (LibraryIndex.view_at (Format.tag r)) (at level 10).
    Theorem extracted r:In r plan -> (Format.tag r=?0)=false ->
      exists a leaf,
        placed b r a /\ mask b r leaf /\
        PlacedLibrary.at_index (Format.tag r)=Some (master_of r,leaf) /\
        LeafSummary.realizes (master_of r) leaf /\
        view r=LeafSummary.abstract (master_of r) leaf /\
        bound b r a leaf /\ internal b r a leaf.
    Proof.
      intros I K. destruct (location b B r I K) as [a C].
      destruct (WaveCircuit.selected r I K) as [leaf [X [M [V [d D]]]]].
      exists a,leaf. split;[exact C|]. destruct C as [lo [hi [k [_ [_ [_ [G F]]]]]]].
      destruct (registered _ _ _ _ _ _ (table b B) G) as [_ [_ [_ [_ [_ [c [J [N A]]]]]]]].
      destruct (derived _ _ _ _ _ _ D) as [T U].
      split.
      - destruct (proj1 (proj2 (proj2 B)) c J) as [w [W H]].
        rewrite N,T in W. pose proof (unique_span _ _ W) as K1. subst w.
        exists c. exact (conj J (conj N (conj A (conj T (conj H U))))).
      - split;[exact X|]. split;[exact M|]. split;[exact V|].
        destruct (Hierarchy.directory _ _ _ _ _ (table b B) _ _ _ _ G) as [L [Y J1]].
        split.
        + intros j i P.
          destruct (PinMap.bind _ _ _ _ (directory _ B) I K V J1 Y _ _ P)
            as [Z [W [p [J2 H]]]].
          exists p. split;[exact J2|]. split;[exact H|]. split;[exact Z|]. split.
          * apply F. unfold NetNames.expose. now apply in_map.
          * cbn [NetNames.place terminal]. rewrite H. exact W.
        + destruct M as [_ [_ [_ [_ [_ [Q _]]]]]].
          intros R Y1 p q J2 J3 J4.
          exact (Hierarchy.local_path _ _ _ _ _ _ _ _ _ V Q Y1 L Y J2 J3 J4).
    Qed.
  End Cells.
End RouteScene.
