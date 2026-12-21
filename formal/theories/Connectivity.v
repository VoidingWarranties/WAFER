(* SPDX-License-Identifier: Apache-2.0 *)
(* Spanning forests for opens. Complete spatial partition for shorts.
   Observations are stated on bare metal with no certificate fields. *)
From WAFER Require Export Contact.
From Coq Require Import ZArith List Bool Lia.
Import ListNotations Contact.
Module Connectivity.
  Local Open Scope uint63_scope.
  Inductive path (s:list piece) (R:piece -> piece -> Prop) : piece -> piece -> Prop :=
  | edge p q : In p s -> In q s -> R p q -> path s R p q
  | reverse p q : path s R p q -> path s R q p
  | join p q r : path s R p q -> path s R q r -> path s R p r.
  Definition interpretation R :=
    (forall p q, sure p q = true -> R p q) /\
    (forall p q, R p q -> possible p q = true).
  Definition equivalent s :=
    forall R, interpretation R ->
    (forall p, In p s -> exists q,
       In q s /\ terminal q <> 0 /\ path s R p q) /\
    (forall p q, In p s -> In q s -> terminal p <> 0 -> terminal q <> 0 ->
       (path s R p q <-> terminal p = terminal q)).
  Lemma possible_interpretation :
    interpretation (fun p q => possible p q = true).
  Proof. split; [apply bounded|auto]. Qed.
  Lemma endpoints s R p q : path s R p q -> In p s /\ In q s.
  Proof. intro H. induction H; tauto. Qed.

  Definition annotate (data:Format.words) (s:list piece) :=
    let step '(i,rs) p := (i+1,Mark p (PArray.get data i)::rs) in
    rev_append (snd (fold_left step s (0,[]))) [].
  Definition covers (s:list piece) (rs:list marked) :=
    forall p, In p s <-> exists r, In r rs /\ area r = p.
  Lemma cover data s : covers s (annotate data s).
  Proof.
    intro p. unfold annotate. rewrite rev_append_rev,app_nil_r.
    set (step := fun '(i,rs) p => (i+1,Mark p (PArray.get data i)::rs)).
    assert (H:forall t i rs, In p (map area (snd (fold_left step t (i,rs)))) <->
                           In p t \/ In p (map area rs)).
    { induction t as [|x t IH]; intros i rs; [simpl;tauto|].
      change (In p (map area (snd (fold_left step t (i+1,Mark x (PArray.get data i)::rs)))) <-> In p (x::t) \/ In p (map area rs)).
      rewrite IH. cbn [In map area]. tauto. }
    pose proof (H s 0 []) as E. rewrite in_map_iff in E. simpl in E. setoid_rewrite <- in_rev. firstorder.
  Qed.

  Definition table := PArray.array (option marked).
  Definition member (rs:list marked) (a:table) :=
    forall i r, PArray.get a i = Some r -> In r rs.
  Definition tables (n m:int) (rs:list marked) :=
    let put '(i,all,anchors) r :=
      let all' := PArray.set all i (Some r) in
      let anchors' := if rank r =? 0 then PArray.set anchors (label r) (Some r)
                      else anchors in
      (i+1,all',anchors') in
    let '(_,a,b) := fold_left put rs (0,PArray.make n None,PArray.make m None) in (a,b).
  Lemma empty rs n : member rs (PArray.make n None).
  Proof. intros i r E. rewrite PArray.get_make in E. discriminate. Qed.
  Lemma insert rs a i r : member rs a -> In r rs -> member rs (PArray.set a i (Some r)).
  Proof.
    intros H I j s E. destruct (i =? j) eqn:J.
    - apply Uint63.eqb_spec in J. subst j. destruct (i <? PArray.length a) eqn:L.
      + rewrite PArray.get_set_same in E by assumption. now injection E as <-.
      + apply (H i). rewrite PArray.get_out_of_bounds by exact L.
        rewrite PArray.get_out_of_bounds in E by now rewrite PArray.length_set.
        now rewrite PArray.default_set in E.
    - rewrite PArray.get_set_other in E by (intro; subst; now rewrite Uint63.eqb_refl in J).
      exact (H _ _ E).
  Qed.
  Lemma tables_ok n m rs :
    member rs (fst (tables n m rs)) /\ member rs (snd (tables n m rs)).
  Proof.
    unfold tables. generalize (empty rs n) (empty rs m) (incl_refl rs).
    generalize (PArray.make n (@None marked)), (PArray.make m (@None marked)).
    assert (A:forall t i a b, member rs a -> member rs b -> incl t rs ->
      let '(_,a',b') := fold_left
       (fun '(j,u,v) r => (j+1,PArray.set u j (Some r),
         if rank r =? 0 then PArray.set v (label r) (Some r) else v))
       t (i,a,b) in member rs a' /\ member rs b').
    { induction t as [|r t IH]; intros i a b HA HB I; [cbn;split;assumption|].
      cbn [fold_left]. apply IH.
      - apply insert; [exact HA|apply I;now left].
      - destruct (rank r =? 0); [apply insert; [exact HB|apply I;now left]|exact HB].
      - intros v V. apply I;now right. }
    intros a b H K D. specialize (A _ 0 _ _ H K D).
    destruct (fold_left _ _ _) as [[i u] v] eqn:E.
    exact A.
  Qed.
  Definition pin r := terminal (area r).
  Definition bind r := (pin r =? 0) || (pin r =? label r).
  Definition step (a roots:table) r :=
    valid (area r) && negb (label r =? 0) && bind r &&
    if rank r =? 0 then
      match PArray.get roots (label r) with
      | Some s => (pin s =? label r) && sure (area r) (area s)
      | None => false
      end
    else
      match PArray.get a (parent r) with
      | Some s => (rank s <? rank r) && (label s =? label r) && sure (area r) (area s)
      | None => false
      end.
  Section Verified.
    Variables (s:list piece) (rs:list marked) (R:piece -> piece -> Prop) (a roots:table).
    Hypotheses (full:covers s rs) (physical:interpretation R)
               (all:member rs a) (anchors:member rs roots)
               (checks:forall r, In r rs -> step a roots r = true)
               (clear:clean rs).
    Lemma here r : In r rs -> In (area r) s.
    Proof. intro I. apply full. now exists r. Qed.
    Lemma pins r : In r rs -> pin r <> 0 -> pin r = label r.
    Proof.
      intros I N. pose proof (checks _ I) as C.
      unfold step,bind in C. rewrite !andb_true_iff,orb_true_iff,!Uint63.eqb_spec in C.
      tauto.
    Qed.
    Lemma nonzero r : In r rs -> label r <> 0.
    Proof.
      intro I. pose proof (checks _ I) as C. unfold step in C.
      rewrite !andb_true_iff,negb_true_iff,<- not_true_iff_false,Uint63.eqb_spec in C.
      tauto.
    Qed.
    Lemma climb n : forall r, In r rs -> (Z.to_nat (to_Z (rank r)) <= n)%nat ->
      exists t, PArray.get roots (label r) = Some t /\ In t rs /\
        pin t = label r /\ path s R (area r) (area t).
    Proof.
      induction n using lt_wf_ind. intros r I L.
      pose proof (checks _ I) as C. unfold step in C. apply andb_true_iff in C as [_ C].
      destruct (rank r =? 0) eqn:E.
      - destruct (PArray.get roots _) as [t|] eqn:T; [|discriminate].
        rewrite andb_true_iff,Uint63.eqb_spec in C. destruct C as [U V].
        pose proof (anchors _ _ T) as J.
        exists t. split; [reflexivity|]. split; [exact J|]. split; [exact U|].
        apply edge; [now apply here|now apply here|exact (proj1 physical _ _ V)].
      - destruct (PArray.get a _) as [t|] eqn:T; [|discriminate].
        rewrite !andb_true_iff,Uint63.ltb_spec,Uint63.eqb_spec in C.
        destruct C as [[U D] V]. pose proof (all _ _ T) as J.
        apply Z2Nat.inj_lt in U; try apply to_Z_bounded.
        destruct (H (Z.to_nat (to_Z (rank t))) ltac:(lia) t J (Nat.le_refl _))
          as [q [Q [K [B P]]]]. rewrite <- D.
        exists q. split; [exact Q|]. split; [exact K|]. split; [exact B|].
        apply (join _ _ _ (area t)); [|exact P].
        apply edge; [now apply here|now apply here|exact (proj1 physical _ _ V)].
    Qed.
    Lemma common p q :
      path s R p q ->
      forall r t, In r rs -> In t rs -> area r = p -> area t = q -> label r = label t.
    Proof.
      intro P. induction P; intros u v I J U V.
      - subst p q. pose proof (proj2 physical _ _ H1) as M.
        unfold possible in M. apply orb_true_iff in M as [K|K]; [|now apply clear].
        unfold internal in K. rewrite !andb_true_iff, !negb_true_iff in K.
        destruct K as [[[_ _] A] B].
        rewrite <- not_true_iff_false,Uint63.eqb_spec in A. apply Uint63.eqb_spec in B.
        change (pin u <> 0) in A. change (pin u = pin v) in B.
        rewrite <- (pins _ I A),<- (pins _ J ltac:(congruence)). exact B.
      - symmetry. now apply IHP.
      - destruct (proj1 (full q) (proj2 (endpoints _ _ _ _ P1))) as [w [W Q]].
        transitivity (label w); [now apply IHP1|now apply IHP2].
    Qed.
    Theorem no_opens r t :
      In r rs -> In t rs -> label r = label t -> path s R (area r) (area t).
    Proof.
      intros I J E.
      destruct (climb _ _ I (Nat.le_refl _)) as [x [X [_ [_ U]]]].
      destruct (climb _ _ J (Nat.le_refl _)) as [y [Y [_ [_ V]]]].
      rewrite E in X. rewrite X in Y. injection Y as <-.
      apply (join _ _ _ (area x)); [exact U|now apply reverse].
    Qed.
    Theorem attached p : In p s ->
      exists q, In q s /\ terminal q <> 0 /\ path s R p q.
    Proof.
      intro P. apply full in P as [r [I <-]].
      destruct (climb _ _ I (Nat.le_refl _)) as [x [X [J [B U]]]].
      exists (area x). split; [now apply here|].
      split; [change (pin x <> 0); rewrite B; now apply nonzero|exact U].
    Qed.
    Theorem same_net p q : In p s -> In q s -> terminal p <> 0 -> terminal q <> 0 ->
      (path s R p q <-> terminal p = terminal q).
    Proof.
      intros P Q. apply full in P as [r [I <-]]. apply full in Q as [t [J <-]].
      change (pin r <> 0 -> pin t <> 0 -> path s R (area r) (area t) <-> pin r = pin t).
      intros A B. rewrite (pins _ I A),(pins _ J B).
      split; [intro H; now apply (common _ _ H)|now apply no_opens].
    Qed.
  End Verified.
  Fixpoint every {T} (f:T -> bool) xs :=
    match xs with
    | [] => true
    | x::xs => if f x then every f xs else false
    end.
  Lemma every_ok {T} (f:T -> bool) xs :
    every f xs = true -> forall x, In x xs -> f x = true.
  Proof.
    induction xs as [|y xs IH]; [intros _ x F; contradiction|].
    cbn. destruct (f y) eqn:Y; [|discriminate]. intros H x [<- | I]; auto.
  Qed.
  Definition forest rs n m :=
    let '(a,roots) := tables n m rs in every (step a roots) rs.
  Definition check fuel base scale capacity data s :=
    let rs := annotate data s in
    forest rs (PArray.length data) capacity && tree fuel true base base scale rs.
  Theorem sound fuel base scale capacity data s :
    check fuel base scale capacity data s = true -> equivalent s.
  Proof.
    unfold check,forest. remember (annotate data s) as rs eqn:E.
    pose proof (cover data s) as F. rewrite <- E in F.
    pose proof (tables_ok (PArray.length data) capacity rs) as A.
    destruct (tables _ _ _) as [a roots]. destruct A as [U V].
    rewrite andb_true_iff. intros [H0 T] R I. pose proof (every_ok _ _ H0) as H.
    pose proof (complete _ _ _ _ _ _ T) as K.
    split; [exact (attached _ _ _ _ _ F I U V H)|exact (same_net _ _ _ _ _ F I U V H K)].
  Qed.
End Connectivity.
