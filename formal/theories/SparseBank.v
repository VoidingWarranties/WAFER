(* SPDX-License-Identifier: Apache-2.0 *)
(* Patch a bank with a default value instead of materializing a
   potentially four-gigabyte list. Later segments win on overlap. *)
From Sable Require Export IndexRam Rows PatchList.
From Coq Require Import List NArith Bool Lia.
Import ListNotations.
Module SparseBank.
  Local Open Scope N_scope.
  Definition value (b:IndexRam.bank) d j:=match IndexRam.find b j with
    | Some v=>v|None=>d end.
  Definition holds (b:IndexRam.bank) d (xs:list N):=
    forall j x,nth_error xs j=Some x -> value b d (N.of_nat j)=x.
  Lemma uniform d n:holds IndexRam.blank d (repeat d n).
  Proof.
    intros j x J. unfold value. rewrite IndexRam.missing.
    apply nth_error_In in J. now apply repeat_spec in J.
  Qed.
  Lemma after b a xs j:a+N.of_nat (length xs)<=j ->
    IndexRam.find (IndexRam.fill b a xs) j=IndexRam.find b j.
  Proof.
    revert b a. induction xs as [|x xs IH];intros b a H;[reflexivity|].
    cbn [length] in H. cbn [IndexRam.fill]. rewrite IH by lia. apply IndexRam.other. lia.
  Qed.
  Theorem overwrite b d xs a ys:holds b d xs ->
    (a+length ys<=length xs)%nat ->
    holds (IndexRam.fill b (N.of_nat a) ys) d (PatchList.put xs a ys).
  Proof.
    intros K L j v E. rewrite PatchList.writes in E by exact L.
    destruct (Nat.leb_spec0 a j);cbn [andb] in E.
    - destruct (Nat.ltb_spec0 j (a+length ys)) as [U|U].
      + unfold value. replace (N.of_nat j) with (N.of_nat a+N.of_nat (j-a)) by lia.
        now rewrite (IndexRam.filled _ _ _ _ _ E).
      + unfold value. rewrite after by lia. exact (K _ _ E).
    - unfold value. rewrite IndexRam.before by lia. exact (K _ _ E).
  Qed.
  Definition lookup b d n a:=if a<?n then Some (value b d a) else None.
  Theorem at_index b d xs a:holds b d xs ->
    lookup b d (N.of_nat (length xs)) a=nth_error xs (N.to_nat a).
  Proof.
    intro K. unfold lookup. destruct (N.ltb_spec a (N.of_nat (length xs))) as [L|L].
    - destruct (nth_error xs (N.to_nat a)) as [x|] eqn:H.
      + specialize (K _ _ H). rewrite N2Nat.id in K. now rewrite K.
      + apply nth_error_None in H. lia.
    - symmetry. apply nth_error_None. lia.
  Qed.
  Definition omit v:=match v with Some 0=>None|_=>v end.
  Lemma reading a xs j:Snapshot.get (Rows.sparse a xs) 4 (a+N.of_nat j)=omit (nth_error xs j).
  Proof.
    revert a j. induction xs as [|x xs IH];intros a [|j];try reflexivity.
    - cbn [Rows.sparse nth_error]. rewrite N.add_0_r.
      destruct x;[apply Rows.outside;lia|apply Snapshot.written].
    - cbn [Rows.sparse nth_error]. replace (a+N.of_nat (S j)) with (a+1+N.of_nat j) by lia.
      destruct (x=?0);[apply IH|rewrite Snapshot.distinct by (right;lia);apply IH].
  Qed.
  Lemma outside xs r a:r<>4 -> Snapshot.get (Rows.sparse 0 xs) r a=None.
  Proof.
    intro N0. generalize 0 as j. induction xs as [|x xs IH];intro j;[reflexivity|].
    cbn [Rows.sparse]. destruct (x=?0);[apply IH|rewrite Snapshot.distinct by auto;apply IH].
  Qed.
  Lemma slots xs r tail a j:
    Snapshot.get tail r (a+N.of_nat j)=None ->
    Snapshot.get (Rows.vector r a xs tail) r (a+N.of_nat j)=nth_error xs j.
  Proof.
    revert a j. induction xs as [|x xs IH];intros a [|j] H;[exact H|exact H| |].
    - rewrite N.add_0_r. apply Snapshot.written.
    - cbn [Rows.vector nth_error]. rewrite Snapshot.distinct by (right;lia).
      replace (a+N.of_nat (S j)) with (a+1+N.of_nat j) in * by lia. apply IH;exact H.
  Qed.
  Definition base tabs n mem bytes r a:=
    if r=?8 then lookup tabs (Records.pair Records.null 0) n a else
    if r=?4 then omit (lookup mem 0 bytes a) else None.
  Theorem backing tabs ts mem xs:holds tabs (Records.pair Records.null 0) ts -> holds mem 0 xs ->
    IndexRam.models (IndexRam.raw (base tabs (N.of_nat (length ts)) mem (N.of_nat (length xs))))
      (Rows.vector 8 0 ts (Rows.sparse 0 xs)).
  Proof.
    intros T M r a. rewrite IndexRam.begin_at. unfold base.
    destruct (N.eqb_spec r 8) as [->|N0].
    - rewrite (at_index _ _ _ _ T).
      pose proof (slots ts 8 (Rows.sparse 0 xs) 0 (N.to_nat a) (outside xs 8 (0+N.of_nat (N.to_nat a)) ltac:(discriminate))) as E.
      now rewrite N2Nat.id,N.add_0_l in E.
    - rewrite Rows.skip by auto. destruct (N.eqb_spec r 4) as [->|N1].
      + rewrite (at_index _ _ _ _ M). pose proof (reading 0 xs (N.to_nat a)) as E.
        now rewrite N2Nat.id,N.add_0_l in E.
      + now rewrite outside.
  Qed.
  Lemma labels bs t:Rows.labels bs t=Rows.labels bs []++t.
  Proof.
    induction bs as [|[[a d] e] bs IH];[reflexivity|].
    cbn [Rows.labels Snapshot.put]. now rewrite IH.
  Qed.
  Lemma vector r xs i t:Rows.vector r i xs t=Rows.vector r i xs []++t.
  Proof.
    revert i. induction xs as [|x xs IH];intro i;[reflexivity|].
    cbn [Rows.vector Snapshot.put]. now rewrite IH.
  Qed.
  Lemma rest bs u v r a:Snapshot.get u r a=Snapshot.get v r a ->
    Snapshot.get (Rows.labels bs u) r a=Snapshot.get (Rows.labels bs v) r a.
  Proof.
    intro T. induction bs as [|[[i d] j] bs IH];[exact T|].
    cbn [Rows.labels Snapshot.put Snapshot.get]. now rewrite IH.
  Qed.
  Theorem attach m ts xs bs:
    IndexRam.models m (Rows.vector 8 0 ts (Rows.sparse 0 xs)) ->
    IndexRam.models (IndexRam.apply_to m (Rows.labels bs []))
      (Rows.vector 8 0 ts (Rows.labels bs (Rows.sparse 0 xs))).
  Proof.
    intro H. pose proof (IndexRam.append _ _ (Rows.labels bs []) H) as J.
    intros r a. rewrite J,<-labels. destruct (N.eq_dec 8 r) as [<-|N0].
    - rewrite Rows.other by discriminate.
      pose proof (slots ts 8 (Rows.sparse 0 xs) 0 (N.to_nat a)) as K.
      pose proof (slots ts 8 (Rows.labels bs (Rows.sparse 0 xs)) 0 (N.to_nat a)) as L.
      rewrite !N2Nat.id,!N.add_0_l in K,L. rewrite K,L;try reflexivity.
      + rewrite Rows.other by discriminate. apply outside. discriminate.
      + apply outside. discriminate.
    - rewrite Rows.skip by exact N0. apply rest. now rewrite Rows.skip by exact N0.
  Qed.
  Definition prefix idx count current maximum args gs keys desc sigs :=
    Snapshot.put (Snapshot.put
      (Rows.vector 2 0 (map Linear.raw args)
      (Rows.vector 5 0 gs (Rows.vector 11 0 keys
      (Rows.vector 6 0 desc (Rows.vector 7 0 sigs [])))))
      0 1 (Records.pair current maximum))
      0 0 (Records.pair idx count).
  Definition install idx count current maximum args gs keys desc sigs bs tabs mem :=
    let m:=IndexRam.raw (base tabs count mem (65536*current)) in
    let n:=IndexRam.apply_to m (Rows.labels bs []) in
    IndexRam.apply_to n (prefix idx count current maximum args gs keys desc sigs).
  Theorem pack idx count current maximum args gs keys desc sigs bs tabs mem ts xs:
    count=N.of_nat (length ts) -> 65536*current=N.of_nat (length xs) ->
    holds tabs (Records.pair Records.null 0) ts -> holds mem 0 xs ->
    IndexRam.models (install idx count current maximum args gs keys desc sigs bs tabs mem)
      (Rows.pack (Rows.Bundle idx count current maximum args gs keys desc sigs ts bs xs)).
  Proof.
    intros -> L T M. unfold install. rewrite L.
    pose proof (attach _ _ _ bs (backing _ _ _ _ T M)) as H.
    pose proof (IndexRam.append _ _ (prefix idx (N.of_nat (length ts)) current maximum args gs keys desc sigs) H) as K.
    unfold prefix in K. cbn [Snapshot.put app] in K.
    rewrite (vector 2 _ 0 _) in K. rewrite <-app_assoc in K.
    rewrite (vector 5 _ 0 _) in K. rewrite <-app_assoc in K.
    rewrite (vector 11 _ 0 _) in K. rewrite <-app_assoc in K.
    rewrite (vector 6 _ 0 _) in K. rewrite <-app_assoc in K.
    rewrite <-!vector in K. exact K.
  Qed.
End SparseBank.
