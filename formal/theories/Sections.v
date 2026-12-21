(* SPDX-License-Identifier: Apache-2.0 *)
(* Custom sections can occur any number of times, including at the
   beginning and end. Their names are UTF-8, their payloads opaque. *)
From WAFER Require Export Declarations.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Reader.
Import World Reader Consumption.
Module Sections.
  Local Open Scope N_scope.
  Definition peek tag a :=
    match byte a with Some (x,_)=>x=?tag|None=>false end.
  Definition custom :=
    let! _:=expect 0 in let! n:=u32 in let! a:=here in
    let! _:=Utf8.name in let! b:=here in let! _:=check (b<=?a+n) in
    let! _:=many (N.to_nat (a+n- b)) byte in ret tt.
  Fixpoint skip n : read unit :=
    match n with
    | O=>Reader.fail
    | S k=>fun a=>if peek 0 a then (let! _:=custom in skip k) a else Some (tt,a)
    end.
  Definition gap : read unit := fun a=>skip (S (length (rest a))) a.
  Definition take {A} tag (p:read A) (def:A) : read A :=
    let! _:=gap in fun a=>if peek tag a then section tag p a else Some (def,a).
  Inductive padding : cursor -> cursor -> Prop :=
    | stop a : peek 0 a=false -> padding a a
    | step a b c : custom a=Some (tt,b) -> padding b c -> padding a c.
  Definition item {A} tag (p:read A) def a x z :=
    exists b,padding a b /\
      ((peek tag b=false /\ x=def /\ b=z) \/ section tag p b=Some (x,z)).
  Lemma begins a tag u : expect tag a=Some (tt,u) -> peek tag a=true.
  Proof. intro E. apply exact_byte in E. unfold peek. now rewrite E,N.eqb_refl. Qed.
  Lemma bytes n a xs b :
    many n byte a=Some (xs,b) -> pc b=pc a+N.of_nat n.
  Proof.
    revert a xs b. induction n;intros a xs b E;[inversion E;subst;lia|].
    apply then_read in E as [x [c [X F]]]. apply then_read in F as [ts [d [K Q]]].
    inversion Q;subst. rewrite Nat2N.inj_succ. pose proof (IHn _ _ _ K).
    pose proof (proj1 (proj2 (octet _ _ _ X))). lia.
  Qed.
  Lemma custom_ok : advances custom.
  Proof.
    apply bind_ok;[apply expect_ok|]. intro. apply bind_ok;[apply unsigned|]. intro.
    apply bind_ok;[apply here_ok|]. intro. apply bind_ok;[apply Utf8.name_ok|]. intro.
    apply bind_ok;[apply here_ok|]. intro. apply bind_ok;[apply check_ok|]. intro.
    apply bind_ok;[apply many_ok,byte_ok|intro;apply ret_ok].
  Qed.
  Theorem measured_custom a z : custom a=Some (tt,z) ->
    exists b n c name d payload,byte a=Some (0,b) /\ u32 b=Some (n,c) /\
    Utf8.name c=Some (name,d) /\ many (length payload) byte d=Some (payload,z) /\
    pc z=pc c+n.
  Proof.
    intro E. apply then_read in E as [[] [b [H E]]]. apply exact_byte in H.
    apply then_read in E as [n [c [U E]]]. apply then_read in E as [i [t [X E]]]. inversion X;subst i t.
    apply then_read in E as [ys [d [V E]]]. apply then_read in E as [j [u [Y E]]]. inversion Y;subst j u.
    apply then_read in E as [[] [v [Z0 E]]]. unfold check in Z0.
    destruct (pc d<=?pc c+n) eqn:Q;[|discriminate]. inversion Z0;subst v. apply N.leb_le in Q.
    apply then_read in E as [xs [w [R K]]]. inversion K;subst w.
    exists b,n,c,ys,d,xs. split;[exact H|]. split;[exact U|]. split;[exact V|].
    split;[now rewrite (many_length _ _ _ _ _ R)|].
    pose proof (bytes _ _ _ _ R) as A. rewrite N2Nat.id in A. lia.
  Qed.

  Lemma custom_complete a b n c name d payload z :
    byte a=Some (0,b) -> u32 b=Some (n,c) -> Utf8.name c=Some (name,d) ->
    many (length payload) byte d=Some (payload,z) -> pc z=pc c+n ->
    custom a=Some (tt,z).
  Proof.
    intros E U V K L. pose proof (bytes _ _ _ _ K) as A.
    unfold custom. apply then_read. exists tt,b. split;[now apply exact_byte|].
    unfold bind,here,check. rewrite U,V,(proj2 (N.leb_le (pc d) (pc c+n)) ltac:(lia)).
    cbn [ret]. replace (N.to_nat (pc c+n-pc d)) with (length payload) by lia.
    now rewrite K.
  Qed.
  Lemma custom_start a b : custom a=Some (tt,b) -> peek 0 a=true /\ pc a<pc b.
  Proof.
    intro E. destruct (measured_custom _ _ E) as [u [n [c [x [d [xs [H [Y [_ [_ L]]]]]]]]]].
    split;[unfold peek;now rewrite H|]. pose proof (unsigned_step _ _ _ Y).
    pose proof (octet _ _ _ H). lia.
  Qed.
  Lemma skip_ok n a b : skip n a=Some (tt,b) -> padding a b.
  Proof.
    revert a. induction n;intros a H;[discriminate|]. cbn [skip] in H.
    destruct (peek 0 a) eqn:P.
    - apply then_read in H as [[] [c [E F]]]. exact (step _ _ _ E (IHn _ F)).
    - inversion H;subst. now apply stop.
  Qed.
  Lemma skip_complete a b : padding a b ->
    forall n,(length (rest a)<n)%nat -> skip n a=Some (tt,b).
  Proof.
    intro E. induction E;intros [|n] L;try lia;cbn [skip].
    - now rewrite H.
    - destruct (custom_start _ _ H) as [P0 U]. rewrite P0. apply then_read.
      exists tt,b. split;[exact H|]. apply IHE.
      pose proof (smaller _ _ (custom_ok _ _ _ H) U). lia.
  Qed.
  Lemma skips a b : gap a=Some (tt,b) <-> padding a b.
  Proof. split;[apply skip_ok|intro;apply skip_complete;auto]. Qed.
  Lemma gap_ok : advances gap.
  Proof.
    intros a [] b H. apply skips in H. induction H;[apply same|].
    exact (compose _ _ _ (custom_ok _ _ _ H) IHpadding).
  Qed.
  Lemma field {A} tag (p:read A) def a x z :
    take tag p def a=Some (x,z) <-> item tag p def a x z.
  Proof.
    unfold take. rewrite then_read. split.
    - intros [[] [b [P0 E]]]. exists b. split;[now apply skips|].
      destruct (peek tag b) eqn:L;[now right|inversion E;subst;left;auto].
    - intros [b [P0 [[E [-> ->]]|K]]].
      + exists tt,z. rewrite E,skips. now split.
      + exists tt,b. rewrite skips. split;[exact P0|].
        pose proof K as Y. apply then_read in Y as [[] [c [X _]]].
        now rewrite (begins _ _ _ X).
  Qed.
  Lemma section_ok {A} tag (p:read A) :
    advances p -> advances (section tag p).
  Proof. intro H. apply bind_ok;[apply expect_ok|intro;now apply sized_ok]. Qed.
  Lemma take_ok {A} tag (p:read A) def :
    advances p -> advances (take tag p def).
  Proof.
    intro H. apply bind_ok;[apply gap_ok|]. intros [] a x b E.
    destruct (peek tag a);[exact (section_ok _ _ H _ _ _ E)|inversion E;subst;apply same].
  Qed.
End Sections.
