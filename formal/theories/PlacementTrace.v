(* SPDX-License-Identifier: Apache-2.0 *)
(* A true placement bit can only come from reading an instance in the
   main GDS structure. Its exposed mask rectangles persist to the end. *)
From Sable Require Export Hierarchy.
From Coq Require Import List Bool Lia ZArith Uint63.
Import ListNotations.
Module PlacementTrace.
  Local Open Scope uint63_scope.
  Import Assembly GdsElement.
  Definition preserves s u:=sites u=sites s /\ incl (shapes s) (shapes u).
  Lemma route_keeps s l via bs:preserves s (route s l via bs).
  Proof.
    split;[reflexivity|]. unfold route. cbn [shapes].
    generalize (shapes s) as ps. induction bs as [|b bs IH];intro ps.
    - apply incl_refl.
    - cbn [fold_left]. eapply incl_tran;[|apply IH]. apply incl_tl,incl_refl.
  Qed.
  Local Opaque route Pads.equal inside Manhattan.polygon.
  Lemma drawing s u l d bs:draw s l d bs=Some u -> preserves s u.
  Proof.
    unfold draw. destruct (forallb _ _);[|discriminate].
    destruct (_ && _ && _);[injection 1 as <-;apply route_keeps|].
    destruct ((67 <=? l) && (l <=? 70) && (d =? 44));[injection 1 as <-;apply route_keeps|].
    destruct ((l =? 71) && (d =? 16)).
    - destruct bs as [|b [|b' bs]];try discriminate.
      injection 1 as <-. split;[reflexivity|apply incl_refl].
    - destruct ((l =? 235) && (d =? 4) && negb (boundary (pads s))).
      + destruct bs as [|b [|b' bs]];try discriminate.
        destruct (Pads.equal _ _);[|discriminate].
        injection 1 as <-. split;[reflexivity|apply incl_refl].
      + destruct (_ && _);[|discriminate]. injection 1 as <-.
        split;[reflexivity|apply incl_refl].
  Qed.
  Definition flag s i:=PArray.get (seen (sites s)) i=true.
  Definition introduced t u i e:=exists master key mx my pt r v,
    e=Instance master key mx my pt /\
    NetNames.instance t master key=Some (r,v) /\ Format.name r=i /\
    incl (NetNames.expose t r v (Sites.Put mx my pt)) (shapes u).
  Definition adds t s u e:=
    incl (shapes s) (shapes u) /\
    forall i,flag u i -> flag s i \/ introduced t u i e.
  Lemma retained t s u e:preserves s u -> adds t s u e.
  Proof. intros [E I]. split;[exact I|]. unfold flag. rewrite E. auto. Qed.
  Local Opaque Sites.install NetNames.instance NetNames.expose.
  Lemma accepted t s u e:consume t s e=Some u -> adds t s u e.
  Proof.
    destruct e as [l d ps| |l d p k|m k x y p];cbn [consume];try discriminate.
    - destruct (Manhattan.polygon ps);[|discriminate].
      intro H. apply retained. exact (drawing _ _ _ _ _ H).
    - destruct (_ && _);[|discriminate]. injection 1 as <-.
      apply retained. split;[reflexivity|apply incl_refl].
    - unfold install. destruct (NetNames.instance _ _ _) as [[r v]|] eqn:E;[|discriminate].
      destruct (PArray.get _ _);[discriminate|]. destruct (Sites.install _ _ _);[|discriminate].
      injection 1 as <-. split.
      + cbn [shapes]. rewrite rev_append_rev. apply incl_appr,incl_refl.
      + intros i H. destruct (Uint63.eq_dec (Format.name r) i) as [K|D].
        * right. exists m,k,x,y,p,r,v. split;[reflexivity|].
          split;[exact E|]. split;[exact K|]. cbn [shapes]. rewrite rev_append_rev.
          apply incl_appl. intros q Q. exact (proj1 (in_rev _ _) Q).
        * left. unfold flag in H. cbn [seen sites] in H.
          rewrite PArray.get_set_other in H by exact D. exact H.
  Qed.
  Lemma lift t u v i e:incl (shapes u) (shapes v) ->
    introduced t u i e -> introduced t v i e.
  Proof.
    intros I [m [k [x [y [p [r [w [E [A [N L]]]]]]]]]].
    exists m,k,x,y,p,r,w. exact (conj E (conj A (conj N (incl_tran L I)))).
  Qed.
  Definition recorded f t u p r i:=exists a b e,
    (to_Z p<=to_Z a)%Z /\ (to_Z b<=to_Z r)%Z /\
    read f a=Some (b,e) /\ introduced t u i e.
  Theorem locate f t p s r u:sequence f (consume t) p s r u ->
    incl (shapes s) (shapes u) /\
    forall i,flag u i -> flag s i \/ recorded f t u p r i.
  Proof.
    induction 1 as [p s|p s q a e r u E L B A _ [J U]].
    - split;[apply incl_refl|auto].
    - destruct (accepted _ _ _ _ A) as [D I]. split;[exact (incl_tran D J)|].
      intros i F. destruct (U i F) as [K|[x [y [z [M W]]]]].
      + destruct (I _ K) as [O|O];[now left|]. right. exists p,q,e.
        apply Uint63.leb_spec in B. exact (conj (Z.le_refl _) (conj B (conj E (lift _ _ _ _ _ J O)))).
      + right. exists x,y,z. split;[|exact W]. apply Uint63.ltb_spec in L. lia.
  Qed.
  Theorem set_bit f t p r u:sequence f (consume t) p (initial t) r u ->
    forall i,flag u i -> recorded f t u p r i.
  Proof.
    intros H i F. destruct (proj2 (locate _ _ _ _ _ _ H) _ F) as [B|B];[|exact B].
    unfold flag,initial in B. cbn [sites seen] in B. rewrite PArray.get_make in B. discriminate B.
  Qed.
  Lemma coverage t ls u:ready t ls u=true ->
    forall i,In i (Sites.range 0 (NetNames.size t)) ->
    (Format.tag (PArray.get (NetNames.cells t) i)=?0)=false -> flag u i.
  Proof.
    unfold ready. intros H i I K. apply andb_true_iff in H as [H _].
    apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [_ H].
    unfold complete in H. pose proof (Connectivity.every_ok _ _ H _ I) as E.
    cbv beta in E. rewrite Bool.eqb_true_iff,K in E. exact E.
  Qed.
End PlacementTrace.
