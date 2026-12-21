(* SPDX-License-Identifier: Apache-2.0 *)
(* Boolean operations on rectilinear layers, with a pointwise semantics. *)
From WAFER Require Export Manhattan.
From Coq Require Import List ZArith Bool Lia.
Import ListNotations Contact Manhattan.
Module Clip.
  Local Open Scope uint63_scope.
  Definition minimum x y := if x <=? y then x else y.
  Definition maximum x y := if x <=? y then y else x.
  Definition meet p q :=
    Box (maximum (left p) (left q)) (maximum (bottom p) (bottom q))
        (minimum (right p) (right q)) (minimum (top p) (top q)).
  Definition live p := (left p <? right p) && (bottom p <? top p).
  Definition intersection (xs ys:list box) :=
    flat_map (fun p => filter live (map (meet p) ys)) xs.
  Definition minus q p :=
    let b := meet p q in
    if live b then filter live
      [Box (left p) (bottom p) (left b) (top p);
       Box (right b) (bottom p) (right p) (top p);
       Box (left b) (bottom p) (right b) (bottom b);
       Box (left b) (top b) (right b) (top p)]
    else [p].
  Definition subtract xs ys := fold_left (fun a q => flat_map (minus q) a) ys xs.
  Definition empty {A:Type} (xs:list A) := match xs with [] => true | _ => false end.
  Definition contained xs ys := empty (subtract xs ys).
  Definition disjoint xs ys := empty (intersection xs ys).
  Definition pixel x y xs := existsb (ink x y) xs.
  Lemma min_spec x y : to_Z (minimum x y) = Z.min (to_Z x) (to_Z y).
  Proof.
    unfold minimum. destruct (x <=? y) eqn:E.
    - apply Uint63.leb_spec in E. now rewrite Z.min_l.
    - rewrite <- not_true_iff_false,Uint63.leb_spec in E. lia.
  Qed.
  Lemma max_spec x y : to_Z (maximum x y) = Z.max (to_Z x) (to_Z y).
  Proof.
    unfold maximum. destruct (x <=? y) eqn:E.
    - apply Uint63.leb_spec in E. now rewrite Z.max_r.
    - rewrite <- not_true_iff_false,Uint63.leb_spec in E. lia.
  Qed.
  Lemma dot x y r : ink x y r = true <->
     (to_Z (left r) <= to_Z x < to_Z (right r) /\
      to_Z (bottom r) <= to_Z y < to_Z (top r))%Z.
  Proof. unfold ink. now rewrite andb_true_iff,!Manhattan.inside. Qed.
  Lemma meet_ok x y p q : ink x y (meet p q) = ink x y p && ink x y q.
  Proof.
    apply eq_true_iff_eq. rewrite andb_true_iff,!dot.
    cbn [meet left right bottom top]. rewrite !max_spec,!min_spec. lia.
  Qed.
  Lemma live_ok x y b : ink x y b = true -> live b = true.
  Proof. unfold live. rewrite dot,andb_true_iff,!Uint63.ltb_spec. lia. Qed.
  Lemma filtered x y xs : pixel x y (filter live xs) = pixel x y xs.
  Proof.
    induction xs as [|a xs IH]; [reflexivity|].
    unfold pixel in *. cbn [filter]. destruct (live a) eqn:L.
    - cbn [existsb]. now rewrite IH.
    - cbn [existsb]. rewrite IH. destruct (ink x y a) eqn:E; [|reflexivity].
      apply live_ok in E. congruence.
  Qed.
  Lemma singleton x y p : pixel x y [p] = ink x y p.
  Proof. unfold pixel. cbn [existsb]. now rewrite orb_false_r. Qed.
  Lemma minus_ok x y p q :
    pixel x y (minus q p) = ink x y p && negb (ink x y q).
  Proof.
    unfold minus. destruct (live (meet p q)) eqn:H.
    - rewrite filtered. unfold pixel. cbn [existsb]. rewrite orb_false_r.
      apply eq_true_iff_eq. rewrite !orb_true_iff,andb_true_iff,negb_true_iff.
      rewrite <- not_true_iff_false,!dot.
      unfold live in H. rewrite andb_true_iff,!Uint63.ltb_spec in H.
      cbn [meet left right bottom top] in *. rewrite !max_spec,!min_spec in *.
      lia.
    - rewrite singleton. destruct (ink x y p) eqn:A, (ink x y q) eqn:B; try reflexivity.
      assert (V:ink x y (meet p q) = true) by now rewrite meet_ok,A,B.
      now apply live_ok in V; congruence.
  Qed.
  Lemma union x y xs ys : pixel x y (xs++ys) = pixel x y xs || pixel x y ys.
  Proof. apply existsb_app. Qed.
  Lemma intersection_ok x y xs ys :
    pixel x y (intersection xs ys) = pixel x y xs && pixel x y ys.
  Proof.
    induction xs as [|a xs IH]; [reflexivity|].
    change (pixel x y (filter live (map (meet a) ys) ++ intersection xs ys) =
      (ink x y a || pixel x y xs) && pixel x y ys).
    rewrite union,filtered,IH, andb_orb_distrib_l. f_equal.
    clear IH. induction ys as [|b ys IH]; [symmetry;apply andb_false_r|].
    change (ink x y (meet a b) || pixel x y (map (meet a) ys) =
            ink x y a && (ink x y b || pixel x y ys)).
    now rewrite IH,meet_ok,andb_orb_distrib_r.
  Qed.
  Lemma layer_minus x y xs q :
    pixel x y (flat_map (minus q) xs) = pixel x y xs && negb (ink x y q).
  Proof.
    induction xs as [|p xs IH]; [reflexivity|].
    change (pixel x y (minus q p ++ flat_map (minus q) xs) =
      (ink x y p || pixel x y xs) && negb (ink x y q)).
    now rewrite union,minus_ok,IH,andb_orb_distrib_l.
  Qed.
  Lemma subtract_ok x y xs ys :
    pixel x y (subtract xs ys) = pixel x y xs && negb (pixel x y ys).
  Proof.
    revert xs. induction ys as [|q ys IH]; intro xs.
    - cbn [subtract fold_left]. symmetry. apply andb_true_r.
    - change (pixel x y (subtract (flat_map (minus q) xs) ys) =
              pixel x y xs && negb (ink x y q || pixel x y ys)).
      now rewrite IH,layer_minus,negb_orb,andb_assoc.
  Qed.
  Theorem contained_ok xs ys : contained xs ys = true ->
    forall x y, pixel x y xs = true -> pixel x y ys = true.
  Proof.
    unfold contained. intros E x y X.
    pose proof (subtract_ok x y xs ys) as K. destruct (subtract xs ys); [|discriminate].
    rewrite X in K. destruct (pixel x y ys); [reflexivity|discriminate].
  Qed.
  Theorem disjoint_ok xs ys : disjoint xs ys = true ->
    forall x y, pixel x y xs = true -> pixel x y ys = false.
  Proof.
    unfold disjoint. intros E x y X.
    pose proof (intersection_ok x y xs ys) as K. destruct (intersection xs ys); [|discriminate].
    rewrite X in K. now symmetry.
  Qed.
  (* A GDS polygon may split a single rectangular channel into strips.
     Coalesce only pieces that share an entire vertical edge. *)
  Definition before p q :=
    if bottom p =? bottom q then
      if top p =? top q then left p <? left q else top p <? top q
    else bottom p <? bottom q.
  Fixpoint put p xs :=
    match xs with
    | [] => [p]
    | q::qs => if before p q then p::xs else q::put p qs
    end.
  Definition merge xs r :=
    match xs with
    | [] => [r]
    | p::ps =>
      if live p && live r && (bottom p =? bottom r) && (top p =? top r) && (right p =? left r)
      then Box (left p) (bottom p) (right r) (top p)::ps
      else r::xs
    end.
  Definition coalesce xs := rev_append (fold_left merge (fold_right put [] xs) []) [].
  Lemma put_ok x y p xs : pixel x y (put p xs) = ink x y p || pixel x y xs.
  Proof.
    induction xs as [|q qs IH]; [reflexivity|]. cbn [put].
    destruct (before p q); [reflexivity|].
    change (ink x y q || pixel x y (put p qs) = ink x y p || (ink x y q || pixel x y qs)).
    rewrite IH. now destruct (ink x y p),(ink x y q).
  Qed.
  Lemma merge_ok x y p xs : pixel x y (merge xs p) = ink x y p || pixel x y xs.
  Proof.
    destruct xs as [|q qs]; [reflexivity|]. unfold merge.
    destruct (_ && _ && _ && _ && _) eqn:E; [|reflexivity].
    unfold pixel. cbn [existsb]. rewrite orb_assoc. f_equal.
    unfold live in E. rewrite !andb_true_iff,!Uint63.eqb_spec,!Uint63.ltb_spec in E.
    apply eq_true_iff_eq. rewrite orb_true_iff,!dot. cbn [top left right bottom]. destruct E as [[[K B] T] R]. rewrite B,T,R in K |- *. lia.
  Qed.
  Theorem coalesce_ok x y xs : pixel x y (coalesce xs) = pixel x y xs.
  Proof.
    assert (I:forall rs, pixel x y (fold_right put [] rs) = pixel x y rs).
    { induction rs; [reflexivity|]. cbn [fold_right]. now rewrite put_ok,IHrs. }
    assert (M:forall rs acc, pixel x y (fold_left merge rs acc) = pixel x y rs || pixel x y acc).
    { induction rs as [|p rs IH]; intro acc; [reflexivity|].
      cbn [fold_left]. rewrite IH,merge_ok.
      change (pixel x y rs || (ink x y p || pixel x y acc) =
        (ink x y p || pixel x y rs) || pixel x y acc).
      now rewrite orb_assoc,(orb_comm (pixel x y rs)). }
    unfold coalesce. rewrite rev_append_rev,app_nil_r.
    assert (R:forall rs, pixel x y (rev rs) = pixel x y rs).
    { induction rs as [|p rs IH]; [reflexivity|].
      cbn [rev]. rewrite union,singleton,IH,orb_comm. reflexivity. }
    rewrite R,M,I. now apply orb_false_r.
  Qed.
End Clip.
