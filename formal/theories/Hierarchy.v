(* SPDX-License-Identifier: Apache-2.0 *)
(* Local paths, instance ownership and the lifted connection relation. *)
From Sable Require Export Assembly.
From Coq Require Import List Bool ZArith Lia.
Import ListNotations Contact Connectivity LeafSummary.
Module Hierarchy.
  Local Open Scope uint63_scope.

  Lemma separate t r v a p s w b q :
    NetNames.small r (terminal p) = true ->
    NetNames.small s (terminal q) = true ->
    internal (NetNames.place t r v a p) (NetNames.place t s w b q) = true ->
    Format.name r = Format.name s /\ terminal p = terminal q.
  Proof.
    unfold internal. rewrite !andb_true_iff. intros A B [[[_ E] _] _].
    now apply (NetNames.injective _ _ _ _ A B), Uint63.eqb_spec.
  Qed.
  Lemma bounds r v p :
    (Format.name r <? 120000) = true ->
    NetNames.visible v = true ->
    In p (geometry v) ->
    NetNames.small r (terminal p) = true /\ NetNames.uid r (terminal p) <> 0.
  Proof.
    unfold NetNames.visible,NetNames.small. rewrite andb_true_iff.
    intros N [V _] I. rewrite forallb_forall in V. specialize (V p I).
    apply andb_true_iff in V as [P L].
    assert (U:NetNames.small r (terminal p) = true) by (unfold NetNames.small;now rewrite N,L).
    split; [exact U|].
    intro E. pose proof (NetNames.code _ _ U) as H. rewrite E in H.
    apply Uint63.ltb_spec in P. change (to_Z 0) with 0%Z in P,H.
    pose proof (proj1 (to_Z_bounded (Format.name r))). lia.
  Qed.
  Theorem local_path t r v a m leaf R p q :
    v = abstract m leaf ->
    reachable leaf ->
    interpretation R ->
    (Format.name r <? 120000) = true ->
    NetNames.visible v = true ->
    In p (geometry v) -> In q (geometry v) ->
    terminal (NetNames.place t r v a p) <> 0 ->
    (internal (NetNames.place t r v a p) (NetNames.place t r v a q) = true <->
     path (metal leaf) R p q).
  Proof.
    intros V H I N L P Q D.
    pose proof (bounds _ _ _ N L P) as [A C].
    pose proof (bounds _ _ _ N L Q) as [B _].
    assert (S:In p (surface leaf) /\ In q (surface leaf)) by (subst v; auto).
    rewrite (H R I p q (proj1 S) (proj2 S)).
    split; [intro E;exact (proj2 (separate _ _ _ _ _ _ _ _ _ A B E))|].
    intro E. unfold internal. cbn [terminal owner NetNames.place] in D |- *.
    rewrite <- E,!Uint63.eqb_refl,!andb_true_iff,!negb_true_iff.
    rewrite <- !not_true_iff_false,!Uint63.eqb_spec. tauto.
  Qed.

  Lemma array_entry {T:Set} (d:T) vs i :
    PArray.get (Format.array_of d vs) i = d \/ In (PArray.get (Format.array_of d vs) i) vs.
  Proof.
    set (P:=fun v => v=d \/ In v vs).
    assert (H:forall xs n a, incl xs vs -> (forall i, P (PArray.get a i)) ->
        P (PArray.get (snd (fold_left (fun '(j,t) x => (j+1,PArray.set t j x))
                                              xs (n,a))) i)).
    { induction xs as [|v xs IH]; intros n a I A; [exact (A i)|].
      cbn [fold_left]. apply IH.
      - intros x X. apply I;now right.
      - intro j. destruct (n =? j) eqn:E.
        + apply Uint63.eqb_spec in E. subst j.
          destruct (n <? PArray.length a) eqn:B.
          * rewrite PArray.get_set_same by exact B. right. apply I. now left.
          * specialize (A n). rewrite PArray.get_out_of_bounds in A by exact B.
            rewrite PArray.get_out_of_bounds by now rewrite PArray.length_set.
            now rewrite PArray.default_set.
        + rewrite PArray.get_set_other; [apply A|intro;subst;now rewrite Uint63.eqb_refl in E]. }
    unfold Format.array_of. apply H; [apply incl_refl|].
    intro j. rewrite PArray.get_make. now left.
  Qed.
  Local Opaque NetNames.record_row NetNames.visible NetNames.present Format.rows
    Format.capacity Format.count Format.names Format.tabulate Exact.range.
  Lemma directory lib w leaves vs t :
    NetNames.build lib w leaves vs = Some t ->
    forall master key r v, NetNames.instance t master key = Some (r,v) ->
      (Format.name r <? 120000) = true /\ NetNames.visible v = true /\ In v vs.
  Proof.
    unfold NetNames.build.
    destruct (_ && _ && _ && _) eqn:E; [|discriminate].
    rewrite !andb_true_iff in E. destruct E as [[[H _] _] _].
    injection 1 as <-. intros master key r v.
    unfold NetNames.instance. destruct (NetNames.lookup _ _ _ _ _) as [i|] eqn:L; [|discriminate].
    destruct (_ && _ && _ && _ && _ && _) eqn:A; [|discriminate].
    injection 1 as <- <-. rewrite !andb_true_iff in A.
    destruct A as [[[[[N B] _] _] _] _]. split; [exact N|].
    assert (K:forall j, let u:=PArray.get (Format.array_of alias (alias::vs)) j in
        negb (Format.equal (Format.cellname (usage u)) []) = true ->
        NetNames.visible u = true /\ In u vs).
    { intro j. cbv zeta. intro D.
      destruct (array_entry alias (alias::vs) j) as [F|[F|F]].
      - rewrite F in D. discriminate.
      - rewrite <- F in D. discriminate.
      - split; [now apply (proj1 (forallb_forall _ _) H)|exact F]. }
    apply K. exact B.
  Qed.

  Lemma witness {A B:Type} (P:A->B->Prop) xs ys :
    Forall2 P xs ys -> forall y, In y ys -> exists x, In x xs /\ P x y.
  Proof.
    intro H. induction H; intros v I; [contradiction|].
    destruct I as [<-|I]; [exists x;split;[now left|assumption]|].
    destruct (IHForall2 v I) as [z [Z V]]. exists z;split;[now right|exact V].
  Qed.
  Definition certified t g refs defs ms r v a :=
    (forall i, In i (NetNames.ports v) ->
       exists p, In p (NetNames.expose t r v a) /\
         owner p = NetNames.uid r i /\ terminal p = NetNames.connection t r v i) /\
    exists m d leaf, In m ms /\ derive g refs defs m d = Some leaf /\
      v = abstract m leaf /\ realizes m leaf /\
      forall R, interpretation R -> forall p q, In p (geometry v) -> In q (geometry v) ->
       terminal (NetNames.place t r v a p) <> 0 ->
       (internal (NetNames.place t r v a p) (NetNames.place t r v a q) = true <->
        path (metal leaf) R p q).
  Theorem component g refs defs ms lib w leaves vs t :
    Forall2 (represents g refs defs) ms vs ->
    NetNames.build lib w leaves vs = Some t ->
    forall master key r v, NetNames.instance t master key = Some (r,v) ->
      forall a, certified t g refs defs ms r v a.
  Proof.
    intros F T master key r v I a.
    destruct (directory _ _ _ _ _ T _ _ _ _ I) as [N [V J]].
    destruct (witness _ _ _ F _ J) as [m [M [d [leaf [D [L A]]]]]].
    split; [exact (NetNames.all_ports _ _ _ _ V)|].
    exists m,d,leaf. split; [exact M|]. split; [exact D|].
    split; [exact A|]. split; [exact L|].
    destruct L as [_ [_ [_ [_ [_ [H _]]]]]].
    intros R B p q P Q. now apply (local_path t r v a m leaf R p q).
  Qed.
End Hierarchy.
