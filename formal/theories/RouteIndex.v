(* SPDX-License-Identifier: Apache-2.0 *)
(* Project the two lookup structures used by the layout reader. Neither
   projection depends on the order of the extracted GDS library cells. *)
From WAFER Require Export PlanRows Hierarchy.
From Coq Require Import List Bool Lia ZArith Uint63.
Import ListNotations CellLogic.
Module RouteIndex.
  Local Open Scope uint63_scope.
  Import Format.
  Lemma collect (T:Set) (f:int->T) n i j ts:
    (Z.of_nat n=to_Z j)%Z -> (i <? j)=true -> In (f i) (Exact.collect f n j ts).
  Proof.
    revert j ts. induction n as [|n IH];intros j ts E L;apply Uint63.ltb_spec in L.
    - pose proof (Uint63.to_Z_bounded i). cbn [Z.of_nat] in E. lia.
    - cbn [Exact.collect].
      assert (Y:to_Z (j-1)=Z.of_nat n).
      { rewrite Uint63.sub_spec,Uint63.to_Z_1,Z.mod_small;pose proof (Uint63.to_Z_bounded j);lia. }
      destruct (Uint63.eq_dec i (j-1)) as [->|N].
      + assert (H:forall k u xs t,In t xs -> In t (Exact.collect f k u xs)).
        { induction k;intros u xs t I;[exact I|]. cbn [Exact.collect]. apply IHk. now right. }
        apply H. now left.
      + apply IH;[now symmetry|]. apply Uint63.ltb_spec.
        assert (A:to_Z i<>to_Z (j-1)) by (intro H;now apply N,Uint63.to_Z_inj).
        lia.
  Qed.
  Lemma range i n:(i <? n)=true -> In i (Sites.range 0 n).
  Proof.
    intro L. unfold Sites.range,Exact.range.
    pose proof (collect _ (fun k=>0+k) _ _ n []
      (Z2Nat.id _ (proj1 (Uint63.to_Z_bounded n))) L) as H.
    assert (Z:0+i=i).
    { apply Uint63.to_Z_inj. rewrite Uint63.add_spec,Uint63.to_Z_0,Z.add_0_l.
      apply Z.mod_small,Uint63.to_Z_bounded. }
    cbv beta in H. now rewrite Z in H.
  Qed.
  Definition addr ds r:=if tag r=?0 then ds else PArray.set ds (name r) r.
  Definition pins (ws:words) r:=
    if tag r=?0 then PArray.set ws (dest (item r)) (hd 0 (args (item r))) else ws.
  Definition selected n rs:=fold_left addr rs (PArray.make n blank).
  Definition mapped rs:=fold_left pins rs (tabulate first 0 (fun i=>i)).
  Lemma scan vs used n rs a:
    let b:=fold_left (NetNames.record_row vs used n) rs a in
    NetNames.dictionary b=fold_left addr rs (NetNames.dictionary a) /\
    NetNames.pins b=fold_left pins rs (NetNames.pins a).
  Proof.
    revert a. induction rs as [|r rs IH];intro a;[split;reflexivity|].
    specialize (IH (NetNames.record_row vs used n a r)). cbv zeta in IH |- *.
    cbn [fold_left]. unfold NetNames.record_row in IH |- *.
    unfold addr,pins. destruct (tag r=?0);exact IH.
  Qed.
  Local Opaque Format.rows Format.capacity Format.count Format.names Format.tabulate
    Exact.range NetNames.visible NetNames.present NetNames.record_row.
  Theorem projections lib w ls vs t:
    NetNames.build lib w ls vs=Some t ->
    let rs:=Exact.range (count w) (PArray.get (rows lib w)) in
    NetNames.size t=capacity w /\
    NetNames.catalog t=array_of LeafSummary.alias (LeafSummary.alias::vs) /\
    NetNames.cells t=selected (capacity w) rs /\ NetNames.alias t=mapped rs.
  Proof.
    unfold NetNames.build. destruct (_ && _ && _ && _);[|discriminate].
    injection 1 as <-. split;[reflexivity|]. split;[reflexivity|].
    exact (scan (array_of LeafSummary.alias (LeafSummary.alias::vs))
      (array_of false (false::map (NetNames.present ls) vs)) (capacity w)
      (Exact.range (count w) (PArray.get (rows lib w)))
      (NetNames.Acc (tabulate first 0 (fun i=>i)) (PArray.make (capacity w) blank) 0 true)).
  Qed.
  Lemma changed {A:Set} (a:PArray.array A) i j x:
    PArray.get (PArray.set a j x) i=x \/ PArray.get (PArray.set a j x) i=PArray.get a i.
  Proof.
    destruct (Uint63.eq_dec j i) as [->|N].
    - destruct (i <? PArray.length a) eqn:E.
      + left. now rewrite PArray.get_set_same by exact E.
      + right. rewrite !PArray.get_out_of_bounds by (try rewrite PArray.length_set;exact E).
        apply PArray.default_set.
    - right. now apply PArray.get_set_other.
  Qed.
  Lemma member n rs i:
    let r:=PArray.get (selected n rs) i in (tag r=?0)=false -> In r rs.
  Proof.
    assert (H:forall ys a,let r:=PArray.get (fold_left addr ys a) i in
       In r ys \/ r=PArray.get a i).
    { induction ys as [|r ys IH];intro a;[now right|].
      cbv zeta. cbn [fold_left]. destruct (IH (addr a r)) as [J|E].
      - left;now right.
      - rewrite E. unfold addr. destruct (tag r=?0);[now right|].
        destruct (changed a i (name r) r) as [J|J];[left;left;now symmetry|now right]. }
    cbv zeta. unfold selected. destruct (H rs (PArray.make n blank)) as [J|E].
    - intros _. exact J.
    - rewrite E,PArray.get_make. discriminate.
  Qed.
End RouteIndex.
