(* SPDX-License-Identifier: Apache-2.0 *)
(* Check the same firmware and construct exactly the arena from
   TreeInit, including the numbering of every allocated pair. *)
From WAFER Require Export ArenaInput TreeInit.
From Coq Require Import List NArith ZArith PeanoNat Bool Lia Uint63.
From Coq Require PArray.
Import ListNotations.
Module ArenaSeed.
  Import TreeHeap ArenaWord ArenaHeap ArenaInput.
  Local Open Scope nat_scope.
  Local Opaque num high.
  Definition same n h b:=represents h b /\ room b=n.
  Definition same_pair n (u:heap*nat) (t:bank*int):=same n (fst u) (fst t) /\ num (snd t)=snd u.
  Definition agree (a:TreeSeed.columns) (ptr:A.array int):=
    A.length ptr=A.length a /\ forall i,num (A.get ptr i)=fst (A.get a i).
  Lemma columns a ptr j k u t:agree a ptr -> num u=k ->
    (j<?A.length ptr)%uint63=true ->
    agree (A.set a j (k,t)) (A.set ptr j u).
  Proof.
    intros [N E] H L. split;[now rewrite !A.length_set|].
    intro i. apply num_lt in L. rewrite !read_write by now rewrite <-?N.
    destruct (Nat.eqb (num i) (num j));[exact H|apply E].
  Qed.
  Lemma push n h b x y:same n h b -> fits b=true ->
    same n (add h (num x) (num y)) (extend b x y).
  Proof. intros [R S0] F. split;[exact (ArenaHeap.append _ _ _ _ R F)|now rewrite size]. Qed.
  Lemma load n rom fuel i b ptr t:program rom fuel i b ptr=Some t ->
    forall h a,same n h b -> agree a ptr ->
    exists q,TreeSeed.load rom fuel i h (length h) a=Some q /\ same n (fst q) t.
  Proof.
    revert i b ptr t. induction fuel as [|fuel IH];intros i b ptr t V h a T G.
    - cbn [program] in V. injection V as <-. exists (h,A.get a i). now split.
    - cbn [program] in V.
      set (w:=A.get rom i) in *.
      set (j:=(i+1)%uint63) in *.
      destruct (((low w<=?i) && (upper w<=?i) && (j<?A.length ptr) && fits b)%uint63)
        eqn:F;[|discriminate].
      apply andb_true_iff in F as [E F]. pose proof (proj2 (proj1 (andb_true_iff _ _) E)) as L.
      pose proof (push _ _ _ (A.get ptr (low w)) (A.get ptr (upper w)) T F) as R.
      rewrite !(proj2 G) in R.
      destruct (IH _ _ _ _ V _ _ R
        (columns a _ j (S (length h)) _ (Sapling.P (snd (A.get a (low w))) (snd (A.get a (upper w))))
          G (proj1 (proj1 T)) L)) as [q [P Y]].
      exists q. split;[|assumption]. cbn [TreeSeed.load].
      change ((TreeROM.low (A.get rom i)<=?i) && (TreeROM.high (A.get rom i)<=?i) &&
        (i+1<?A.length ptr)=true)%uint63 in E.
      rewrite (proj1 G) in E. rewrite E. exact P.
  Qed.
  Local Opaque TreeImage.firmware.
  Local Transparent num.
  Theorem rom n b:image n TreeImage.firmware=Some b ->
    allowed n=true /\ same n TreeSeed.contents b.
  Proof.
    unfold image. set (r:=TreeImage.firmware). set (k:=A.length r).
    destruct (((0<?k) && (k<=?65535) && allowed n)%uint63) eqn:H;[|discriminate].
    apply andb_true_iff in H as [K L]. intro X. split;[assumption|].
    assert (G:agree (A.make (k+1)%uint63 (O,Sapling.T)) (A.make (k+1)%uint63 0%uint63)).
    { split;[now rewrite !A.length_make|]. intro i. rewrite !A.get_make. exact zero. }
    destruct (load _ _ _ _ _ _ _ X _ _ (ArenaHeap.empty _ L) G) as [q [M S0]].
    unfold TreeSeed.contents,TreeSeed.rom,TreeSeed.decode. fold r k. rewrite K.
    unfold num in M. cbn [length] in M. rewrite M. exact S0.
  Qed.
  Local Opaque num.
  Lemma add_pair n x y b r h:same n h b -> pair b x y=Some r ->
    same_pair n (TreeBuild.pair h (num x) (num y)) r.
  Proof.
    intros M. unfold pair. destruct (fits b) eqn:F;[|discriminate].
    injection 1 as <-. exact (conj (push _ _ _ _ _ M F) (proj1 (proj1 M))).
  Qed.
  Lemma bits n x b r:positive_value x b=Some r ->
    forall h,same n h b -> same_pair n (TreeBuild.pos x h) r.
  Proof.
    revert b r. induction x as [x IH|x IH|];intros b r V h M;cbn [positive_value] in V.
    - destruct (positive_value x b) as [[u j]|] eqn:E;[|discriminate].
      destruct (pair u 0%uint63 0%uint63) as [[t i]|] eqn:F;[|discriminate].
      cbn [TreeBuild.pos]. pose proof (IH _ _ E _ M) as D.
      destruct (TreeBuild.pos x h) as [g k]. destruct D as [R Y].
      cbn [fst snd] in R,Y. pose proof (add_pair _ _ _ _ _ _ R F) as T.
      unfold TreeBuild.pair in T. rewrite zero in T. destruct T as [P U]. cbn [fst snd] in P,U.
      pose proof (add_pair _ _ _ _ _ _ P V) as H. now rewrite Y,U in H.
    - destruct (positive_value x b) as [[u j]|] eqn:E;[|discriminate].
      cbn [TreeBuild.pos]. pose proof (IH _ _ E _ M) as D.
      destruct (TreeBuild.pos x h) as [g k]. destruct D as [R Y].
      cbn [fst snd] in R,Y. pose proof (add_pair _ _ _ _ _ _ R V) as T.
      now rewrite zero,Y in T.
    - injection V as <-. exact (conj M zero).
  Qed.
  Lemma number n x b r:amount x b=Some r ->
    forall h,same n h b -> same_pair n (TreeBuild.natural x h) r.
  Proof.
    destruct x as [|x];intros V h M;cbn [amount] in V.
    - injection V as <-. exact (conj M zero).
    - destruct (positive_value x b) as [[u j]|] eqn:E;[|discriminate].
      cbn [TreeBuild.natural]. pose proof (bits _ _ _ _ E _ M) as D.
      destruct (TreeBuild.pos x h) as [g k]. destruct D as [R Y].
      cbn [fst snd] in R,Y. pose proof (add_pair _ _ _ _ _ _ R V) as T.
      now rewrite zero,Y in T.
  Qed.
  Definition same_page (f:TreeBuild.page) (g:ArenaInput.page):=forall x,num (g x)=f x.
  Lemma octets n k b r:cache k b=Some r ->
    forall h,same n h b -> let a:=TreeBuild.octets k h in
    same n (fst a) (fst r) /\ same_page (snd a) (snd r).
  Proof.
    revert r. induction k as [|k IH];intros r V h M;cbn [cache] in V.
    - injection V as <-. exact (conj M (fun _=>zero)).
    - destruct (cache k b) as [[a f]|] eqn:E;[|discriminate].
      destruct (amount _ _) as [[u j]|] eqn:F;[|discriminate].
      injection V as <-. cbn [TreeBuild.octets]. pose proof (IH _ eq_refl _ M) as P.
      destruct (TreeBuild.octets k h) as [t g]. destruct P as [H L].
      cbn [fst snd] in H,L. pose proof (number _ _ _ _ F _ H) as Q.
      destruct (TreeBuild.natural _ _) as [s i]. destruct Q as [K A0]. split;[exact K|].
      intro x. cbn [snd]. destruct (N.eqb x (N.of_nat k));[exact A0|apply L].
  Qed.
  Lemma bytes n xs f g b r:same_page g f -> vector f xs b=Some r ->
    forall h,same n h b -> same_pair n (TreeBuild.vector g xs h) r.
  Proof.
    intros E. revert r. induction xs as [|x xs IH];intros r V h M;cbn [vector] in V.
    - injection V as <-. exact (conj M zero).
    - destruct (vector f xs b) as [[u j]|] eqn:F;[|discriminate].
      cbn [TreeBuild.vector]. pose proof (IH _ eq_refl _ M) as D.
      destruct (TreeBuild.vector g xs h) as [t k]. destruct D as [P Y].
      cbn [fst snd] in P,Y. pose proof (add_pair _ _ _ _ _ _ P V) as H.
      now rewrite Y,E in H.
  Qed.
  Lemma assembled n b xs c ys r ds:same n TreeSeed.contents b ->
    input b xs c ys=Some (r,ds) ->
    let a:=TreeInit.start xs c ys in
    same n (TreeArena.ram a) r /\ map num ds=TreeArena.data a /\
    length ds=2 /\ TreeArena.words a=[].
  Proof.
    intros G. unfold input,ArenaInput.load,TreeInit.start,TreeInit.load.
    destruct (cache _ _) as [[m f]|] eqn:U;[|discriminate].
    pose proof (octets _ _ _ _ U _ G) as L.
    destruct (TreeBuild.octets _ _) as [k z]. destruct L as [Q Z0].
    cbn [fst snd] in Q,Z0.
    destruct (vector _ xs _) as [[a i]|] eqn:V;[|discriminate].
    pose proof (bytes _ _ _ _ _ _ Z0 V _ Q) as E.
    destruct (TreeBuild.vector _ xs _) as [p x]. destruct E as [E X]. cbn [fst snd] in E,X.
    destruct (vector _ ys _) as [[d j]|] eqn:W;[|discriminate].
    pose proof (bytes _ _ _ _ _ _ Z0 W _ E) as F.
    destruct (TreeBuild.vector _ ys _) as [q y]. destruct F as [F Y]. cbn [fst snd] in F,Y.
    destruct (amount _ _) as [[u s]|] eqn:K;[|discriminate].
    pose proof (number _ _ _ _ K _ F) as N.
    destruct (TreeBuild.natural _ _) as [v l]. destruct N as [N B]. cbn [fst snd] in N,B.
    unfold ArenaInput.roots. destruct (pair u i s) as [[t o]|] eqn:A;[|discriminate].
    pose proof (add_pair _ _ _ _ _ _ N A) as H. rewrite X,B in H.
    destruct H as [H O]. cbn [TreeBuild.pair fst snd] in H,O.
    destruct (pair t o j) as [[g w]|] eqn:M;[|discriminate].
    injection 1 as <- <-. pose proof (add_pair _ _ _ _ _ _ H M) as J.
    rewrite Y,O in J. destruct J as [J R]. cbn [TreeBuild.pair fst snd] in J,R.
    split;[exact J|]. split;[|now split]. cbn [TreeArena.data map]. rewrite R.
    f_equal. unfold TreeSeed.root. pose proof (proj1 (proj1 G)) as P.
    unfold top in P. pose proof (sub1 (free b) ltac:(lia)). lia.
  Qed.
End ArenaSeed.
