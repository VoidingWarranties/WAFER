(* SPDX-License-Identifier: Apache-2.0 *)
(* Persistent maps for the monitor. Untouched word locations are absent.
   Linear memory alone assigns zero to an absent byte. *)
From Sable Require Export Snapshot.
From Coq Require Import List NArith Bool Lia FSets.FMapPositive.
Import ListNotations.
Module IndexRam.
  Local Open Scope N_scope.
  Definition table (A:Type):=PositiveMap.t A.
  Definition blank {A:Type}:table A:=PositiveMap.empty A.
  Definition find {A:Type} (t:table A) j:=PositiveMap.find (N.succ_pos j) t.
  Definition save {A:Type} (t:table A) j v:=PositiveMap.add (N.succ_pos j) v t.
  Lemma changed {A:Type} (t:table A) i x:find (save t i x) i=Some x.
  Proof. apply PositiveMap.gss. Qed.
  Lemma other {A:Type} (t:table A) i x j:i<>j -> find (save t i x) j=find t j.
  Proof.
    intro H. apply PositiveMap.gso. intro E. apply (f_equal N.pos) in E.
    rewrite !N.succ_pos_spec in E. lia.
  Qed.
  Lemma missing {A:Type} i:find (@blank A) i=None.
  Proof. apply PositiveMap.gempty. Qed.
  Definition bank:=table N.
  (* A total function represents the frozen initial image. In extracted
     code this closure captures only the explicit patches and lengths. *)
  Definition base:=N->N->option N.
  Record ram:=Ram {updates:table bank; initial:base}.
  Definition region (m:ram) r:=match find (updates m) r with Some t=>t|None=>blank end.
  Definition get m r a:=match find (region m r) a with
    | None=>initial m r a|Some v=>Some v end.
  Definition data m r a:=match get m r a with Some v=>v|None=>0 end.
  Definition put m r a x:=Ram (save (updates m) r (save (region m r) a x)) (initial m).
  Definition models (m:ram) (s:Snapshot.store):=forall r a,get m r a=Snapshot.get s r a.
  Theorem write m s r a x:models m s -> models (put m r a x) (Snapshot.put s r a x).
  Proof.
    intros K t b. destruct (N.eq_dec r t) as [->|R].
    - unfold get,put,region at 1. cbn [updates initial]. rewrite changed. destruct (N.eq_dec a b) as [->|A].
      + now rewrite changed,Snapshot.written.
      + rewrite other by exact A. rewrite Snapshot.distinct by tauto. exact (K _ _).
    - rewrite Snapshot.distinct by tauto.
      unfold get,put,region at 1. cbn [updates initial]. rewrite other by exact R. exact (K _ _).
  Qed.
  Definition insert (m:ram) (row:N*N*N):=let '(r,a,x):=row in put m r a x.
  Definition raw (f:base):=Ram blank f.
  Lemma begin_at f r j:get (raw f) r j=f r j.
  Proof. unfold get,region. cbn [raw updates initial]. now rewrite !missing. Qed.
  Definition apply_to (m:ram) (s:Snapshot.store):=fold_left insert (rev_append s []) m.
  Theorem append m tail s:models m tail -> models (apply_to m s) (s++tail).
  Proof.
    intro H. unfold apply_to. rewrite rev_append_rev,app_nil_r.
    induction s as [|[[r a] x] s IH];[exact H|].
    cbn [rev]. rewrite fold_left_app. exact (write _ _ _ _ _ IH).
  Qed.
  Definition load (s:Snapshot.store):=apply_to (raw (fun _ _=>None)) s.
  Theorem exact s:models (load s) s.
  Proof.
    unfold load. rewrite <-app_nil_r at 2. apply append.
    intros t j. rewrite begin_at. reflexivity.
  Qed.
  Lemma byte m s r a:models m s -> data m r a=Snapshot.data s r a.
  Proof. intro H. unfold data,Snapshot.data. now rewrite H. Qed.
  Fixpoint fill (m:bank) a (xs:list N):=
    match xs with []=>m | x::xs=>fill (save m a x) (a+1) xs end.
  Lemma before m a xs j:j<a ->find (fill m a xs) j=find m j.
  Proof.
    revert m a. induction xs as [|x xs IH];intros m a H;[reflexivity|].
    cbn [fill]. rewrite IH by lia. apply other. lia.
  Qed.
  Lemma filled m a xs j x:nth_error xs j=Some x ->
    find (fill m a xs) (a+N.of_nat j)=Some x.
  Proof.
    revert m a j. induction xs as [|y xs IH];intros m a [|j] H;try discriminate.
    - injection H as ->. cbn [fill N.of_nat]. rewrite N.add_0_r,before by lia. apply changed.
    - cbn [fill]. replace (a+N.of_nat (S j)) with (a+1+N.of_nat j) by lia. apply IH;exact H.
  Qed.
  Fixpoint gather (m:bank) a (n:nat):=
    match n with
    | O=>0
    | S j=>(match find m a with Some x=>x|None=>0 end)+256*gather m (a+1) j end.
  Definition contains (m:bank) (xs:list N):=forall a x,nth_error xs (N.to_nat a)=Some x ->find m a=Some x.
  Theorem vector xs:contains (fill blank 0 xs) xs.
  Proof.
    intros a x H. replace a with (0+N.of_nat (N.to_nat a)) by lia. apply filled;exact H.
  Qed.
  Lemma unpack m xs:contains m xs ->
    forall a n,a+N.of_nat n<=N.of_nat (length xs) ->
      gather m a n=Transactions.unpack (firstn n (skipn (N.to_nat a) xs)).
  Proof.
    intros V a n. revert a. induction n as [|n IH];intros a L;[reflexivity|].
    assert (D:length (skipn (N.to_nat a) xs)=(length xs-N.to_nat a)%nat) by apply skipn_length.
    destruct (skipn (N.to_nat a) xs) as [|x ys] eqn:E;[cbn [length] in D;lia|].
    assert (K:forall (zs:list N) j,skipn j zs=x::ys ->
      nth_error zs j=Some x /\ skipn (S j) zs=ys).
    { intros zs j. revert zs. induction j as [|j R];intros [|y zs] W;try discriminate.
      - injection W as -> ->. now split.
      - exact (R zs W). }
    destruct (K _ _ E) as [F G]. cbn [gather firstn Transactions.unpack].
    rewrite (V _ _ F),IH by lia. replace (N.to_nat (a+1)) with (S (N.to_nat a)) by lia.
    now rewrite G.
  Qed.
  Record rom:=Rom {count:N; bytes:bank; writable:table unit}.
  Definition fetch t a n:=if a+N.of_nat n<=?count t then Some (gather (bytes t) a n) else None.
  Definition mutable t a:=match find (writable t) a with None=>false|Some _=>true end.
  Definition program code flags:=Rom (N.of_nat (length code)) (fill blank 0 code)
    (fold_left (fun t a=>save t a tt) flags blank).
  Lemma code xs flags a n:fetch (program xs flags) a n=Snapshot.code_at xs a n.
  Proof.
    unfold fetch,Snapshot.code_at. cbn [program count bytes].
    destruct (N.leb_spec (a+N.of_nat n) (N.of_nat (length xs)));[|reflexivity].
    now rewrite (unpack _ _ (vector xs)).
  Qed.
  Lemma permission xs flags a:mutable (program xs flags) a=existsb (N.eqb a) flags.
  Proof.
    unfold mutable,program. cbn [writable].
    enough (G:forall t,
      find (fold_left (fun t a=>save t a tt) flags t) a=
        if existsb (N.eqb a) flags then Some tt else find t a).
    { rewrite G,missing. now destruct (existsb _ _). }
    induction flags as [|x xs' IH];intro t;[reflexivity|].
    cbn [fold_left existsb]. rewrite IH. destruct (N.eqb_spec a x) as [->|N].
    - rewrite changed. now destruct (existsb _ _).
    - now rewrite other by congruence.
  Qed.
End IndexRam.
