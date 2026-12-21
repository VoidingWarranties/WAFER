(* SPDX-License-Identifier: Apache-2.0 *)
(* Construct the two byte vectors using a shared cache of 256 roots.
   Account for every allocated value, even unused octets. *)
From WAFER Require Export TreeHeap TreeTypes.
From Coq Require Import List NArith Bool Lia.
Import ListNotations.
Module TreeBuild.
  Import Sapling TreeHeap.
  Local Open Scope N_scope.
  Definition size (h:heap):=N.of_nat (length h).
  Definition grows h u:=forall i t,holds h i t -> holds u i t.
  Definition built h (p:heap*nat) t c:=grows h (fst p) /\ holds (fst p) (snd p) t /\
    size (fst p)<=size h + c.
  Definition pair h x y:=(add h x y,top h).
  Lemma amount h x y:size (add h x y)=size h+1.
  Proof. unfold size,add. cbn [length]. lia. Qed.
  Fixpoint pos (x:positive) h:heap*nat:=match x with
    | xH=>(h,O)
    | xO y=>let '(m,j):=pos y h in pair m O j
    | xI y=>let '(m,j):=pos y h in pair (add m O O) (top m) j end.
  Lemma positive_ok x h:built h (pos x h) (e_positive x) (2*N.pos (Pos.size x)-2).
  Proof.
    induction x as [x H|x H|];cbn [pos e_positive Pos.size].
    1,2:destruct (pos x h) as [m j];unfold built,pair in *;cbn [fst snd] in *;
        destruct H as [U [V C]].
    - split;[intros i t K;apply keep,keep,U,K|].
      split;[apply node;[apply node;apply zero|apply keep,V]|].
      rewrite !amount. lia.
    - split;[intros i t K;apply keep,U,K|].
      split;[apply node;[apply zero|exact V]|]. rewrite amount. lia.
    - split;[intros i t K;exact K|]. split;[apply zero|].
      cbn [fst]. lia.
  Qed.
  Definition natural (x:N) h:=match x with 0=>(h,O)
    | Npos p=>let '(m,j):=pos p h in pair m O j end.
  Lemma bits x n:0<x -> x<2^n -> N.size x<=n.
  Proof.
    intros X Y. rewrite N.size_log2 by lia.
    apply (N.log2_lt_pow2 _ _ X) in Y. lia.
  Qed.
  Theorem number x h n:0<n -> x<2^n -> built h (natural x h) (e_N x) (2*n-1).
  Proof.
    intros A B. destruct x as [|x].
    - split;[intros i t K;exact K|]. split;[apply zero|]. cbn [natural fst]. lia.
    - pose proof (bits (N.pos x) n ltac:(lia) B) as W.
      pose proof (positive_ok x h) as V.
      cbn [natural e_N]. destruct (pos x h) as [m j].
      unfold built,pair in *. cbn [fst snd N.size] in *. destruct V as [U [Y C]].
      split;[intros i t K;apply keep,U,K|]. split;[apply node;[apply zero|exact Y]|].
      rewrite amount. lia.
  Qed.
  Definition page:=N->nat.
  Fixpoint octets n h:heap*page:=match n with
    | O=>(h,fun _=>O)
    | S k=>let '(m,f):=octets k h in
      let '(u,i):=natural (N.of_nat k) m in
      (u,fun x=>if x=?N.of_nat k then i else f x) end.
  Definition table (n:N) h (f:page):=forall x,x<n -> holds h (f x) (e_N x).
  Theorem cache n h:N.of_nat n<=256 ->
    let '(m,f):=octets n h in
    grows h m /\ table (N.of_nat n) m f /\ size m<=size h+15*N.of_nat n.
  Proof.
    induction n as [|n IH];intro B.
    - cbn [octets]. split;[intros i t K;exact K|]. split;[intros x G;lia|lia].
    - cbn [octets]. destruct (octets n h) as [m f].
      destruct (IH ltac:(lia)) as [U [T V]].
      pose proof (number (N.of_nat n) m 8 ltac:(lia) ltac:(change (N.of_nat n<256);lia)) as X.
      destruct (natural _ _) as [u i]. unfold built in X. cbn [fst snd] in X.
      destruct X as [G [I Y]]. split;[intros j t K;apply G,U,K|].
      split;[|lia]. intros x W.
      destruct (N.eqb_spec x (N.of_nat n));[subst x;exact I|apply G,T;lia].
  Qed.
  Fixpoint vector (f:page) xs h:heap*nat:=match xs with
    | []=>(h,O)
    | x::ys=>let '(m,j):=vector f ys h in pair m (f x) j end.
  Theorem bytes h f xs:table 256 h f -> Forall (fun x=>x<256) xs ->
    built h (vector f xs h) (e_list e_N xs) (N.of_nat (length xs)).
  Proof.
    intros V C. induction C as [|x xs K C IH].
    - split;[intros i t J;exact J|]. split;[apply zero|]. cbn [vector fst]. lia.
    - cbn [vector]. destruct (vector f xs h) as [m j]. unfold built,pair in *.
      cbn [fst snd] in *. destruct IH as [U [Y L]]. split;[intros i t J;apply keep,U,J|].
      split;[apply node;[apply U,V,K|exact Y]|]. rewrite amount. cbn [length]. lia.
  Qed.
End TreeBuild.
