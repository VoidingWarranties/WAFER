(* SPDX-License-Identifier: Apache-2.0 *)
(* Exact even-odd fill on the integer GDS grid. Each sample denotes
   a unit square by its lower left corner. Rectangles use half-open
   bounds for rasterization and closed bounds for possible contacts. *)
From Sable Require Export GdsElement Contact.
From Coq Require Import List Bool ZArith Lia.
Import ListNotations GdsElement Contact.
Module Manhattan.
  Local Open Scope uint63_scope.
  Record edge := Span { start : int; finish : int; level : int }.
  Definition covers a b i := (a <=? i) && (i <? b).
  Definition ink x y b :=
    covers (left b) (right b) x && covers (bottom b) (top b) y.
  Fixpoint parity (x y:int) es :=
    match es with
    | [] => false
    | e::es => xorb (covers (start e) (finish e) x && (level e <=? y)) (parity x y es)
    end.
  Fixpoint outline (p:point) (pts:list point) (a:list edge) :=
    match pts with
    | [] => Some a
    | q::qs =>
      let x := fst p in let u := fst q in
      if x =? u then outline q qs a else
      if snd p =? snd q then
        outline q qs ((if x <? u then Span x u (snd p) else Span u x (snd p))::a)
      else None
    end.
  Definition edges pts :=
    match pts with
    | [] => None
    | p::ps => let q := last ps p in
      if (fst p =? fst q) && (snd p =? snd q)
      then outline p ps [] else None
    end.
  Fixpoint insert (dup:bool) a l :=
    match l with
    | [] => [a]
    | b::l => if a <? b then a::b::l else
              if negb dup && (a =? b) then b::l else b::insert dup a l
    end.
  Definition divisions es :=
    fold_left (fun xs e => insert false (start e) (insert false (finish e) xs)) es [].
  Fixpoint events a b es :=
    match es with
    | [] => Some []
    | e::es =>
      if (finish e <=? a) || (b <=? start e) then events a b es else
      if (start e <=? a) && (b <=? finish e)
      then option_map (insert true (level e)) (events a b es)
      else None
    end.
  Fixpoint strips a b floor ys :=
    match ys with
    | [] => Some []
    | l::h::ys =>
      if (floor <=? l) && (l <=? h) then
        let rest := strips a b h ys in
        if l =? h then rest else option_map (cons (Box a l b h)) rest
      else None
    | _ => None
    end.
  Fixpoint sweep (es:list edge) (a:int) xs :=
    match xs with
    | [] => Some []
    | b::xs =>
      if a <? b then
        match events a b es with
        | None => None
        | Some ys =>
          match strips a b 0 ys,sweep es b xs with
          | Some l,Some r => Some (l++r)
          | _,_ => None
          end
        end
      else None
    end.
  Definition confines a b es :=
    forallb (fun e => (a <=? start e) && (finish e <=? b)) es.
  Definition raster es :=
    match divisions es with
    | [] => None
    | x::xs => if confines x (last xs x) es then sweep es x xs else None
    end.
  Definition polygon pts :=
    match edges pts with
    | None => None
    | Some es =>
      match raster es with Some [] => None | r => r end
    end.
  Definition track w (p q:point) :=
    let x := fst p in let y := snd p in let u := fst q in let v := snd q in
    let d := w >> 1 in
    if (x =? u) && negb (y =? v) && (d <=? x) then
      Some [if y <? v then Box (x-d) y (x+d) v else Box (x-d) v (x+d) y]
    else if (y =? v) && negb (x =? u) && (d <=? y) then
      Some [if x <? u then Box x (y-d) u (y+d) else Box u (y-d) x (y+d)]
    else None.
  Fixpoint odd (y:int) ys :=
    match ys with [] => false | l::ys => xorb (l <=? y) (odd y ys) end.
  Lemma odd_insert y z ys :
    odd y (insert true z ys) = xorb (z <=? y) (odd y ys).
  Proof.
    induction ys as [|u ys IH]; [reflexivity|].
    cbn [insert negb andb]. destruct (z <? u); [reflexivity|].
    cbn [odd]. rewrite IH. now destruct (u <=? y),(z <=? y).
  Qed.
  Lemma inside a b i :
    covers a b i = true <-> (to_Z a <= to_Z i < to_Z b)%Z.
  Proof. unfold covers. now rewrite andb_true_iff,Uint63.leb_spec,Uint63.ltb_spec. Qed.
  Lemma events_ok es a b ys x y :
    events a b es = Some ys -> covers a b x = true -> odd y ys = parity x y es.
  Proof.
    intros E X. apply inside in X. revert ys E. induction es as [|e es IH]; intros ys E.
    - injection E as <-. reflexivity.
    - cbn [events] in E. cbn [parity]. destruct ((_ <=? _) || (_ <=? _)) eqn:K.
      + assert (V:covers (start e) (finish e) x = false).
        { rewrite <- not_true_iff_false,inside.
          rewrite orb_true_iff,!Uint63.leb_spec in K. lia. }
        rewrite V. exact (IH _ E).
      + destruct ((_ <=? _) && (_ <=? _)) eqn:K'; [|discriminate].
        destruct (events a b es) as [l|] eqn:T; [|discriminate].
        injection E as <-. rewrite odd_insert,(IH l eq_refl).
        assert (V:covers (start e) (finish e) x = true).
        { rewrite inside. rewrite andb_true_iff,!Uint63.leb_spec in K'. lia. }
        now rewrite V.
  Qed.
  Lemma outside es a b x y :
    confines a b es = true -> covers a b x = false -> parity x y es = false.
  Proof.
    unfold confines. induction es as [|e es IH]; [reflexivity|].
    cbn [forallb parity]. rewrite andb_true_iff. intros [E H] X.
    assert (V:covers (start e) (finish e) x = false).
    { rewrite <- not_true_iff_false,inside in X |- *.
      rewrite andb_true_iff,!Uint63.leb_spec in E. lia. }
    now rewrite V,(IH H X).
  Qed.
  Lemma two_crossings y l h b :
    (l <=? h) = true -> ((y <? h) = true -> b = false) ->
    xorb (l <=? y) (xorb (h <=? y) b) = covers l h y || b.
  Proof.
    intros L H. apply Uint63.leb_spec in L.
    unfold covers. destruct (h <=? y) eqn:E.
    - apply Uint63.leb_spec in E. assert (A:(l <=? y) = true) by (apply Uint63.leb_spec;lia).
      assert (B:(y <? h) = false) by (rewrite <- not_true_iff_false,Uint63.ltb_spec;lia).
      now rewrite A,B; destruct b.
    - rewrite <- not_true_iff_false,Uint63.leb_spec in E.
      assert (B:(y <? h) = true) by (apply Uint63.ltb_spec;lia).
      now rewrite B,(H B); destruct (l <=? y).
  Qed.
  Lemma strips_ok ys a b floor bs x y :
    strips a b floor ys = Some bs ->
    existsb (ink x y) bs = (covers a b x && odd y ys) /\
    ((y <? floor) = true -> odd y ys = false).
  Proof.
    revert ys floor bs. fix IH 1. intros [|l [|h ys]] floor bs E.
    - injection E as <-. split; [symmetry;apply andb_false_r|reflexivity].
    - discriminate.
    - cbn [strips] in E.
      destruct ((_ <=? _) && (_ <=? _)) eqn:L; [|discriminate].
      apply andb_true_iff in L as [A B].
      destruct (strips a b h ys) as [rs|] eqn:R.
      2: destruct (_ =? _) in E; discriminate.
      destruct (IH _ _ _ R) as [I F]. cbn [odd].
      rewrite (two_crossings _ _ _ _ B F). split.
      + destruct (l =? h) eqn:Q.
        * injection E as <-. apply Uint63.eqb_spec in Q. subst h.
          assert (V:covers l l y = false) by (rewrite <- not_true_iff_false,inside;lia).
          now rewrite V.
        * injection E as <-. cbn [existsb ink left right bottom top].
          now rewrite I,andb_orb_distrib_r.
      + intro H. apply Uint63.ltb_spec in H. apply Uint63.leb_spec in A,B.
        assert (V:covers l h y = false) by (rewrite <- not_true_iff_false,inside;lia).
        rewrite V. apply F. apply Uint63.ltb_spec. lia.
  Qed.
  Lemma combined a b c x :
    (to_Z a <= to_Z b <= to_Z c)%Z ->
    covers a b x || covers b c x = covers a c x.
  Proof.
    intro H. apply eq_true_iff_eq. rewrite orb_true_iff,!inside. lia.
  Qed.
  Lemma sweep_ok es xs a bs x y :
    sweep es a xs = Some bs ->
    (to_Z a <= to_Z (last xs a))%Z /\
    existsb (ink x y) bs = (covers a (last xs a) x && parity x y es).
  Proof.
    revert a bs. induction xs as [|b xs IH]; intros a bs H.
    - injection H as <-. cbn [last]. split; [lia|].
      assert (K:covers a a x = false) by (rewrite <- not_true_iff_false,inside;lia).
      now rewrite K.
    - cbn [sweep] in H. destruct (a <? b) eqn:L; [|discriminate].
      apply Uint63.ltb_spec in L.
      destruct (events _ _ _) as [ys|] eqn:E; [|discriminate].
      destruct (strips _ _ _ _) as [l|] eqn:M; [|discriminate].
      destruct (sweep _ _ _) as [r|] eqn:S; [|discriminate].
      injection H as <-. destruct (IH b r S) as [U V].
      assert (K:last (b::xs) a = last xs b).
      { clear. revert a b. induction xs as [|u xs IH]; intros a b; [reflexivity|].
        change (last (u::xs) a = last (u::xs) b). now rewrite (IH a u),(IH b u). }
      rewrite K. split; [lia|].
      rewrite existsb_app,(proj1 (strips_ok _ _ _ _ _ x y M)),V.
      rewrite <- (combined a b (last xs b) x ltac:(lia)).
      destruct (covers a b x) eqn:A; [rewrite (events_ok _ _ _ _ _ y E A)|].
      all: now destruct (covers b (last xs b) x), (parity x y es).
  Qed.
  Theorem pixels pts bs :
    polygon pts = Some bs -> exists es, edges pts = Some es /\
    forall x y, existsb (ink x y) bs = parity x y es.
  Proof.
    unfold polygon. destruct (edges pts) as [es|] eqn:E; [|discriminate].
    unfold raster. destruct (divisions _) as [|a xs]; [discriminate|].
    destruct (confines _ _ _) eqn:B; [|discriminate].
    destruct (sweep _ _ _) as [[|r rs]|] eqn:S; try discriminate.
    intro H. injection H as <-. exists es. split; [reflexivity|].
    intros x y. rewrite (proj2 (sweep_ok _ _ _ _ x y S)).
    destruct (covers _ _ _) eqn:C; [reflexivity|now rewrite (outside _ _ _ _ y B C)].
  Qed.
End Manhattan.
