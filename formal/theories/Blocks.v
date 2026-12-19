(* SPDX-License-Identifier: Apache-2.0 *)
(* Structured binary grammar independent of any code map or memories.
   Each instruction records only the byte cursors relevant at runtime. *)
From Sable Require Export FlatCode.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Reader.
Import World Reader Consumption.
Module Blocks.
  Local Open Scope N_scope.
  Module G:=Zones.
  Module B:=BlockStart.
  Definition entry := (N*N*N)%type.
  Definition position a d e:entry := (pc a,pc d,pc e).
  Inductive kind:=Block|Loop|If.
  Definition tag k := match k with Block=>2|Loop=>3|If=>4 end.
  Definition build k t xs :=
    match k with Block=>G.construct false t xs|Loop=>G.construct true t xs
    |If=>BI_if (OpenLabel.tf t) xs [] end.
  Definition header a k ty c := exists b,byte a=Some (tag k,b) /\ byte b=Some (B.byte ty,c).
  Inductive body : cursor -> list basic_instruction -> list entry -> cursor -> Prop :=
    | nil a : body a [] [] a
    | plain a op b es ms z :
        G.flat a op b -> body b es ms z -> body a (op::es) ms z
    | single a k ty c xs is0 e d es ms z :
        header a k ty c -> body c xs is0 e -> byte e=Some (11,d) -> body d es ms z ->
        body a (build k ty xs::es) (position a d e::is0++ms) z
    | both a ty c xs is0 e alt ys js last d es ms z :
        header a If ty c -> body c xs is0 e -> byte e=Some (5,alt) ->
        body alt ys js last -> byte last=Some (11,d) -> body d es ms z ->
        body a (BI_if (OpenLabel.tf ty) xs ys::es) (position a d alt::is0++js++ms) z.
  Lemma starts a k ty c :
    header a k ty c -> spans a c /\ pc c=pc a+2.
  Proof.
    intros [b [E F]]. destruct (octet _ _ _ E) as [A [L _]].
    destruct (octet _ _ _ F) as [K [U _]]. split;[exact (compose _ _ _ A K)|lia].
  Qed.
  Lemma flat a op b : G.flat a op b -> spans a b /\ pc a<pc b.
  Proof. intro E. exact (FlatCode.progress _ _ _ (FlatCode.complete _ _ _ E)). Qed.
  Theorem span a es ms z : body a es ms z -> spans a z.
  Proof.
    intro H. induction H as [|a op b es ms z X _ I|a k ty c xs bs e d es ms z U _ I E _ J|
      a ty c xs bs e alt ys js last d es ms z U _ I E _ J F _ K].
    - apply same.
    - exact (compose _ _ _ (proj1 (flat _ _ _ X)) I).
    - eapply compose;[exact (proj1 (starts _ _ _ _ U))|]. eapply compose;[exact I|].
      exact (compose _ _ _ (byte_ok _ _ _ E) J).
    - eapply compose;[exact (proj1 (starts _ _ _ _ U))|]. eapply compose;[exact I|].
      eapply compose;[exact (byte_ok _ _ _ E)|]. eapply compose;[exact J|].
      exact (compose _ _ _ (byte_ok _ _ _ F) K).
  Qed.
  Definition mapped m (row:entry):=let '(a,d,e):=row in
    Snapshot.get m 9 a=Some (Records.pair d e).
  Lemma first p a k ty c xs ms e d es ns z :
    CodePort.valid (rom p) a -> header a k ty c ->
    body c xs ms e -> byte e=Some (11,d) -> body d es ns z ->
    mapped (image p) (position a d e) ->
    G.sequence p c xs e -> G.sequence p d es z ->
    G.sequence p a (build k ty xs::es) z.
  Proof.
    intros V H U E _ K I J. destruct k.
    - exact (G.nest p a false ty c xs e d es z V (conj H K) I E J).
    - exact (G.nest p a true ty c xs e d es z V (conj H K) I E J).
    - exact (G.test p a ty c xs e e [] e d es z V (conj H K) I (or_introl (conj eq_refl
        (conj eq_refl eq_refl))) (G.empty p e (G.finish _ _ _ _ I)) E J).
  Qed.

  Theorem ready p a es ms z :
    body a es ms z -> CodePort.valid (rom p) a -> Forall (mapped (image p)) ms ->
    G.sequence p a es z.
  Proof.
    intro H. induction H as [|a op b es ms z X _ I|a k ty c xs bs e d es ms z U L I E M J|
      a ty c xs bs e alt ys js last d es ms z U L I E M J F N K];intros V A.
    - now apply G.empty.
    - exact (G.next p a op b es z V X (I (after _ _ _ V (proj1 (flat _ _ _ X))) A)).
    - apply Forall_cons_iff in A as [Y A]. apply Forall_app in A as [A B0].
      specialize (I (after _ _ _ V (proj1 (starts _ _ _ _ U))) A).
      specialize (J (after _ _ _ (G.finish _ _ _ _ I) (byte_ok _ _ _ E)) B0).
      exact (first _ _ _ _ _ _ _ _ _ _ _ _ V U L E M Y I J).
    - apply Forall_cons_iff in A as [Y A]. rewrite !Forall_app in A. destruct A as [A [B0 C]].
      specialize (I (after _ _ _ V (proj1 (starts _ _ _ _ U))) A).
      specialize (J (after _ _ _ (G.finish _ _ _ _ I) (byte_ok _ _ _ E)) B0).
      specialize (K (after _ _ _ (G.finish _ _ _ _ J) (byte_ok _ _ _ F)) C).
      exact (G.test _ _ _ _ _ _ _ _ _ _ _ _ V (conj U Y) I (or_intror E) J F K).
  Qed.
  Definition key (row:entry) := fst (fst row).
  Definition in_range a z row:=pc a<=key row<pc z.
  Lemma between a es ms z : body a es ms z -> pc a<=pc z.
  Proof. intro H. exact (proj1 (sizes _ _ (span _ _ _ _ H))). Qed.
  Theorem located a es ms z : body a es ms z -> Forall (in_range a z) ms.
  Proof.
    intro H. induction H as [|a op b es ms z X _ I|a k ty c xs bs e d es ms z U L I E M J|
      a ty c xs bs e alt ys js last d es ms z U L I E M J F N K].
    - constructor.
    - pose proof (proj2 (flat _ _ _ X)). eapply Forall_impl;[|exact I]. unfold in_range;intros;lia.
    - pose proof (proj2 (starts _ _ _ _ U)). pose proof (between _ _ _ _ L).
      pose proof (G.distance _ _ _ E). pose proof (between _ _ _ _ M).
      rewrite Forall_cons_iff,Forall_app. unfold in_range. cbn [key position fst]. split;[lia|].
      split;[eapply Forall_impl;[|exact I]|eapply Forall_impl;[|exact J]];unfold in_range,key;intros;lia.
    - pose proof (proj2 (starts _ _ _ _ U)). pose proof (between _ _ _ _ L).
      pose proof (G.distance _ _ _ E). pose proof (between _ _ _ _ M).
      pose proof (G.distance _ _ _ F). pose proof (between _ _ _ _ N).
      rewrite Forall_cons_iff,!Forall_app. unfold in_range. cbn [key position fst]. split;[lia|].
      split;[eapply Forall_impl;[|exact I]|split;[eapply Forall_impl;[|exact J]|eapply Forall_impl;[|exact K]]];
        unfold in_range,key;intros;lia.
  Qed.

  Lemma bounds a es ms z i :
    body a es ms z -> In i (map key ms) -> pc a<=i<pc z.
  Proof.
    intros H V. apply in_map_iff in V as [r [<- V]].
    exact ((proj1 (Forall_forall _ _)) (located _ _ _ _ H) r V).
  Qed.
  Lemma join {A} (xs ys:list A) :
    NoDup xs -> NoDup ys -> (forall i,In i xs -> In i ys -> False) -> NoDup (xs++ys).
  Proof.
    intros X Y. induction X;intros H0;[exact Y|]. constructor.
    - intro E. apply in_app_iff in E as [E|E];[contradiction|]. exact (H0 _ (or_introl eq_refl) E).
    - apply IHX. intros i A0 B0. exact (H0 i (or_intror A0) B0).
  Qed.
  Theorem distinct a es ms z : body a es ms z -> NoDup (map key ms).
  Proof.
    intro H. induction H as [|a op b es ms z X _ I|a k ty c xs bs e d es ms z U L I E M J|
      a ty c xs bs e alt ys js last d es ms z U L I E M J F N K];[constructor|exact I| |].
    - pose proof (proj2 (starts _ _ _ _ U)). pose proof (between _ _ _ _ L).
      pose proof (G.distance _ _ _ E). cbn [map]. rewrite map_app. constructor.
      + intro A. apply in_app_iff in A as [A|A];[apply (bounds _ _ _ _ _ L) in A|apply (bounds _ _ _ _ _ M) in A];
          cbn [key position fst] in A;lia.
      + apply join;[exact I|exact J|]. intros i B0 C0. apply (bounds _ _ _ _ _ L) in B0.
        apply (bounds _ _ _ _ _ M) in C0. lia.
    - pose proof (proj2 (starts _ _ _ _ U)). pose proof (between _ _ _ _ L).
      pose proof (G.distance _ _ _ E). pose proof (between _ _ _ _ M).
      pose proof (G.distance _ _ _ F). cbn [map]. rewrite !map_app. constructor.
      + intro A. rewrite !in_app_iff in A. destruct A as [A|[A|A]];
          [apply (bounds _ _ _ _ _ L) in A|apply (bounds _ _ _ _ _ M) in A|apply (bounds _ _ _ _ _ N) in A];
          cbn [key position fst] in A;lia.
      + apply join;[exact I| |].
        * apply join;[exact J|exact K|]. intros i B0 C0. apply (bounds _ _ _ _ _ M) in B0.
          apply (bounds _ _ _ _ _ N) in C0. lia.
        * intros i B0 C0. apply (bounds _ _ _ _ _ L) in B0.
          apply in_app_iff in C0 as [C0|C0];[apply (bounds _ _ _ _ _ M) in C0|apply (bounds _ _ _ _ _ N) in C0];lia.
  Qed.
End Blocks.
