(* SPDX-License-Identifier: Apache-2.0 *)
(* First pass of the bounded evaluator's collector. Build a relocation
   plan in ascending order by inspecting references in descending
   order. A task may only be produced at a live address. *)
From WAFER Require Export ArenaHeap.
From Coq Require Import List NArith ZArith PeanoNat Bool Lia Uint63.
From Coq Require PArray.
Import ListNotations.
Module ArenaMark.
  Import TreeHeap ArenaWord ArenaHeap.
  Local Open Scope nat_scope.
  Local Opaque num high.
  Definition bits:=A.array bool.
  Definition paint (a:bits) i:=A.set a i true.
  Definition set n (p:mark) (m:bits):=A.length m=n /\
    forall i,num i<num n -> A.get m i=p (num i).
  Lemma seen a k j:num j<num (A.length a) ->
    A.get (paint a k) j=(Nat.eqb (num j) (num k) || A.get a j).
  Proof.
    intro L. unfold paint. destruct (Nat.lt_ge_cases (num k) (num (A.length a))) as [X|X].
    - rewrite (read_write a k true j X). now destruct (Nat.eqb (num j) (num k)).
    - rewrite A.get_set_other by (intro;subst;lia).
      rewrite (proj2 (Nat.eqb_neq (num j) (num k)) ltac:(lia)). reflexivity.
  Qed.
  Lemma two n p m l r:set n p m ->
    set n (include p (num l) (num r)) (paint (paint m r) l).
  Proof.
    intros [B C]. split;[unfold paint;now rewrite !A.length_set|].
    intros i J. unfold include.
    rewrite !seen,C by (unfold paint;now rewrite ?A.length_set,?B).
    now rewrite orb_assoc.
  Qed.
  Definition start n xs:=fold_left paint xs (A.make n false).
  Lemma marked n xs:allowed n=true -> set n (roots (map num xs)) (start n xs).
  Proof.
    unfold allowed. rewrite andb_true_iff. intros [_ L].
    assert (M:forall ys a,A.length a=n ->
      set n (fun j=>roots (map num ys) j || A.get a (word j)) (fold_left paint ys a)).
    { induction ys as [|y ys IH];intros a E.
      - split;[exact E|]. intros j _. cbn [map roots existsb]. now rewrite of_num.
      - destruct (IH (paint a y) ltac:(unfold paint;now rewrite A.length_set)) as [K U].
        split;[exact K|]. intros i J. rewrite U,of_num,seen by (now rewrite ?E).
        unfold roots. cbn [map existsb]. now rewrite !orb_assoc,(orb_comm _ (Nat.eqb (num i) (num y))). }
    destruct (M xs (A.make n false) (ArenaWord.make _ _ L)) as [B K].
    split;[exact B|]. intros i J. unfold start. rewrite (K _ J),A.get_make. now rewrite orb_false_r.
  Qed.
  Record task:=Copy {address:int; first:int; second:int}.
  Record scan:=Scan {limit:int; marks:bits; jobs:list task}.
  Definition row b q:=
    let i:=(limit q-1)%uint63 in
    if A.get (marks q) i then
      let '(l,r):=ArenaHeap.lookup b i in
      Scan i (paint (paint (marks q) r) l) (Copy i l r::jobs q)
    else Scan i (marks q) (jobs q).
  Definition plan b ds:=
    jobs (N.iter (natural (free b-1)%uint63) (row b) (Scan (free b) (start (room b) ds) [])).
  Inductive records (n:nat):relocation->list task->Prop:=
  | initial:records n (Move [] (fun _=>0)) []
  | record p ts i l r:records n p ts ->
      num i<n -> S (top (target p))<=n ->
      records n (push p (num i) (num l) (num r)) (ts++[Copy i l r]).
  Definition prefix h b:=top h<=num (room b) /\
    forall i,num i<top h -> decode (ArenaHeap.lookup b i)=TreeHeap.lookup h (num i).
  Lemma shorter h b l r:prefix ((l,r)::h) b -> prefix h b.
  Proof.
    intros [L E]. assert (G:top ((l,r)::h)=S (top h)) by reflexivity.
    split;[lia|]. intros i B. rewrite E by lia.
    cbn [TreeHeap.lookup]. now rewrite (proj2 (Nat.eqb_neq (num i) (top h)) ltac:(lia)).
  Qed.
  Lemma lower h b:prefix h b -> forall p k m ts,
    num k=top h -> set (room b) p m ->
    exists us,jobs (Nat.iter (length h) (row b) (Scan k m ts))=us++ts /\
      records (num (room b)) (pack h p) us.
  Proof.
    induction h as [|[l r] h IH];intros P p k m ts K M.
    - exists []. split;[reflexivity|constructor].
    - pose proof (shorter _ _ _ _ P) as C. destruct P as [B E].
      change (S (top h)<=num (room b)) in B. change (num k=S (top h)) in K.
      set (i:=(k-1)%uint63). assert (Y:num i=top h) by (unfold i;pose proof (sub1 k ltac:(lia));lia).
      cbn [length]. rewrite Nat.iter_succ_r. unfold row at 2. cbn [limit marks jobs].
      fold i. rewrite (proj2 M i ltac:(lia)),Y. cbn [pack]. destruct (p (top h)) eqn:D.
      + specialize (E i ltac:(change (num i<S (top h));lia)).
        rewrite Y in E. cbn [TreeHeap.lookup] in E. rewrite Nat.eqb_refl in E.
        destruct (ArenaHeap.lookup b i) as [x y] eqn:U. unfold decode in E. cbn [fst snd] in E.
        injection E as <- <-.
        destruct (IH C _ _ _ (Copy i x y::ts) Y (two _ _ _ x y M)) as [us [L R]].
        exists (us++[Copy i x y]). split;[now rewrite <-app_assoc|].
        pose proof (smaller h (include p (num x) (num y))) as A.
        rewrite <-Y at 1. apply record;[assumption|lia|].
        unfold top in *. lia.
      + exact (IH C _ _ _ ts Y M).
  Qed.
  Theorem complete h b ds:allowed (room b)=true -> represents h b ->
    records (num (room b)) (compact h (map num ds)) (plan b ds).
  Proof.
    intros H [E [B F]]. unfold plan,compact. rewrite N2Nat.inj_iter,via.
    assert (C:prefix h b) by (split;[lia|intros;apply F]).
    assert (K:num (free b-1)%uint63=length h).
    { unfold top in E. pose proof (sub1 (free b) ltac:(lia)). lia. }
    destruct (lower _ _ C _ _ _ [] E (marked _ ds H)) as [us [U W]].
    now rewrite K,U,app_nil_r.
  Qed.
End ArenaMark.
