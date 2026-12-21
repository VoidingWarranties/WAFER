(* SPDX-License-Identifier: Apache-2.0 *)
(* Conservative contact bounds and a certified broad phase. All planes
   and coordinates are nonnegative integers in a fixed common frame. *)
From WAFER Require Export Format.
From Coq Require Import ZArith List Bool Lia.
Import ListNotations.
Module Contact.
  Local Open Scope uint63_scope.
  Record box := Box { left : int; bottom : int; right : int; top : int }.
  Record piece := Metal {
    bounds : box; low : int; high : int;
    owner : int; terminal : int
  }.
  Definition valid r :=
    let b := bounds r in
    (left b <? right b) && (bottom b <? top b) && (low r <=? high r).
  Definition both a b c d := (a <=? d) && (c <=? b).
  Definition inside a b c d := (a <? d) && (c <? b).
  Definition xcontact a b := both (left a) (right a) (left b) (right b).
  Definition ycontact a b := both (bottom a) (top a) (bottom b) (top b).
  Definition touch p q :=
    both (low p) (high p) (low q) (high q) &&
    xcontact (bounds p) (bounds q) && ycontact (bounds p) (bounds q).
  Definition solid p := low p =? high p.
  Definition conduct p q :=
    let a := bounds p in let b := bounds q in
    let dx := inside (left a) (right a) (left b) (right b) in
    let dy := inside (bottom a) (top a) (bottom b) (top b) in
    let both_flat := solid p && solid q in
    touch p q && if both_flat then dx || dy else (solid p || solid q) && dx && dy.
  (* A nonzero owner identifies one connected component in one leaf
     instance. Schematic labels start at one. Zero means unlabelled. *)
  Definition internal p q :=
    negb (owner p =? 0) && (owner p =? owner q) &&
    negb (terminal p =? 0) && (terminal p =? terminal q).
  Definition sure p q := internal p q || conduct p q.
  Definition possible p q := internal p q || touch p q.
  Lemma bounded p q : sure p q = true -> possible p q = true.
  Proof.
    unfold sure,possible,conduct. rewrite !orb_true_iff.
    intros [H|H]; [auto|]. apply andb_true_iff in H. tauto.
  Qed.
  Lemma touch_sym p q : touch p q = touch q p.
  Proof.
    unfold touch,xcontact,ycontact,both.
    rewrite (andb_comm (low p <=? high q)), (andb_comm (left _ <=? right (bounds q))),
      (andb_comm (bottom _ <=? top (bounds q))). reflexivity.
  Qed.

  Record marked := Mark { area : piece; hint : int }.
  Definition label r := (hint r >> 22) land 8388607.
  Definition parent r := hint r land 4194303.
  Definition rank r := hint r >> 45.
  Definition compatible r s :=
    (label r =? label s) || negb (touch (area r) (area s)).
  Definition clean (rs:list marked) :=
    forall r s, In r rs -> In s rs -> touch (area r) (area s) = true ->
                label r = label s.
  Fixpoint direct (rs:list marked) :=
    match rs with
    | [] => true
    | r::rest => if forallb (compatible r) rest then direct rest else false
    end.
  Lemma direct_ok rs : direct rs = true -> clean rs.
  Proof.
    induction rs as [|a rs IH]; [intros _ r s F; contradiction|].
    cbn [direct]. destruct (forallb _ _) eqn:H; [|discriminate].
    assert (step:forall s, In s rs -> touch (area a) (area s) = true -> label a = label s).
    { intros s I C. rewrite forallb_forall in H. specialize (H s I).
      unfold compatible in H. rewrite C in H. cbn [negb] in H.
      now rewrite orb_false_r,Uint63.eqb_spec in H. }
    intros D r s [<-|R] [<-|S] T; auto.
    - symmetry. apply step; [exact R|now rewrite touch_sym].
    - now apply (IH D r s).
  Qed.
  Definition begin_at (x:bool) r :=
    (if x then left else bottom) (bounds (area r)).
  Definition end_at (x:bool) r :=
    (if x then right else top) (bounds (area r)).
  Definition place x mid acc r :=
    let '(l,h) := acc in
    (if begin_at x r <=? mid then r::l else l,
     if (mid <? end_at x r) || negb (begin_at x r <=? mid) then r::h else h).
  Definition partition x mid rs := fold_left (place x mid) rs ([],[]).
  Lemma included x mid rs r : In r rs ->
    ((begin_at x r <=? mid) = true -> In r (fst (partition x mid rs))) /\
    ((mid <? end_at x r) || negb (begin_at x r <=? mid) = true -> In r (snd (partition x mid rs))).
  Proof.
    assert (H:forall t l h, In r t ->
      ((begin_at x r <=? mid) = true -> In r (fst (fold_left (place x mid) t (l,h)))) /\
      ((mid <? end_at x r) || negb (begin_at x r <=? mid) = true -> In r (snd (fold_left (place x mid) t (l,h))))).
    { assert (K:forall t l h,
        (In r l -> In r (fst (fold_left (place x mid) t (l,h)))) /\
        (In r h -> In r (snd (fold_left (place x mid) t (l,h))))).
      { induction t as [|s t IH]; intros l h; [simpl;auto|].
        cbn [fold_left place]. destruct (_ <=? _),(_ <? _);
          split; intro I; first [apply (proj1 (IH _ _))|apply (proj2 (IH _ _))]; simpl; auto. }
      induction t as [|s t IH]; intros l h I; [contradiction|].
      cbn [fold_left place]. destruct I as [<-|I]; [|now apply IH].
      split; intro E; rewrite E; [apply (proj1 (K _ _ _))|apply (proj2 (K _ _ _))]; now left. }
    apply H.
  Qed.
  Lemma order x r s : touch (area r) (area s) = true ->
    (begin_at x r <=? end_at x s) = true.
  Proof.
    unfold touch,xcontact,ycontact,both. rewrite !andb_true_iff.
    destruct x; cbn [begin_at end_at]; tauto.
  Qed.
  Lemma cross x mid r s : touch (area r) (area s) = true ->
    (begin_at x r <=? mid) = false ->
    (mid <? end_at x s) || negb (begin_at x s <=? mid) = true.
  Proof.
    intros T R. pose proof (order x r s T) as K.
    rewrite <- not_true_iff_false,Uint63.leb_spec in R. apply Uint63.leb_spec in K.
    apply orb_true_iff. left. apply Uint63.ltb_spec. lia.
  Qed.
  Theorem combine x mid rs :
    clean (fst (partition x mid rs)) ->
    clean (snd (partition x mid rs)) ->
    clean rs.
  Proof.
    intros L H r s R S T. destruct (included x mid rs r R) as [U V].
    destruct (included x mid rs s S) as [A B].
    destruct (begin_at x r <=? mid) eqn:E.
    - destruct (begin_at x s <=? mid) eqn:F.
      + apply L; auto.
      + apply H; [apply V; rewrite <- E at 1|apply B; apply orb_true_r|exact T].
        rewrite touch_sym in T. exact (cross _ _ _ _ T F).
    - apply H; [apply V; apply orb_true_r|apply B; exact (cross _ _ _ _ T E)|exact T].
  Qed.
  Definition small {A} (l:list A) :=
    match l with _::_::_::_::_::_::_::_::_::_::_::_::_ => false | _ => true end.
  Fixpoint tree (fuel:nat) x i j k rs :=
    match fuel with
    | O => direct rs
    | S n => if small rs then direct rs else
        let mid := i+k in
        let '(l,h) := partition x mid rs in
        let step := if x then k else k >> 1 in
        if tree n (negb x) j i step l then tree n (negb x) j mid step h else false
    end.
  Theorem complete n x i j k rs : tree n x i j k rs = true -> clean rs.
  Proof.
    revert x i j k rs. induction n; intros x i j k rs; cbn [tree]; [apply direct_ok|].
    destruct (small rs); [apply direct_ok|].
    destruct (partition x (i+k) rs) as [l h] eqn:E.
    destruct (tree n _ _ _ _ l) eqn:L; [|discriminate]. intro H.
    apply (combine x (i+k)); rewrite E; [exact (IHn _ _ _ _ _ L)|exact (IHn _ _ _ _ _ H)].
  Qed.
End Contact.
