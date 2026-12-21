(* SPDX-License-Identifier: Apache-2.0 *)
(* Two clock-buffer rounds, then the whole network propagates. The
   timing contract allows data nodes to retain charge while the clock
   pair changes. The control values are derived through their devices. *)
From WAFER Require Export StaticCell.
From Coq Require Import List Bool PeanoNat Lia.
Import ListNotations Switch Settled StaticCell.
Module Latch.
  Local Open Scope nat_scope.
  Record storage := Stages {
    inverted : node; buffered : node;
    master_n : node; master_q : node;
    slave_q : node; slave_n : node; output : node
  }.
  Definition clocks t : mask := fun i => Nat.eqb i (inverted t) || Nat.eqb i (buffered t).
  Definition data := internal 2.
  Definition master t v : list fact := [(master_n t,negb v);(master_q t,v)].
  Definition slave t v : list fact := [(slave_q t,v);(slave_n t,negb v);(output t,v)].
  Definition captured t v := master t v ++ slave t v.
  Definition available t c : list fact := [(inverted t,negb c);(buffered t,c)].
  Record phase := Phase {
    level : bool; before : list fact; after : list fact; keep : list fact; known : bool
  }.
  Definition unknown t d := Phase false [] (master t d) [] false.
  Definition low t q d :=
    Phase false (slave t q) (master t d ++ slave t q) [(output t,q)] true.
  Definition high t q := Phase true (master t q) (captured t q) [] true.
  Definition hold t q := Phase true (captured t q) (captured t q) [(output t,q)] true.
  Definition valid (fs:list fact) :=
    forallb (fun a => 4 <=? fst a) fs.
  Definition clock_delay := 2.
  Definition data_delay := 5.
  Definition initial net f d :=
    seed (width net) (supply_inputs [level f;d] ++ before f).
  Definition check net t f d :=
    let s := initial net f d in
    let c := settle net (clocks t) clock_delay s in
    let p := settle net data data_delay c in
    valid (before f) &&
    powered (devices net) c (available t (level f)) &&
    through net (clocks t) clock_delay s (keep f) &&
    through net data data_delay c (keep f) &&
    stable net data p &&
    (negb (known f) || safe (devices net) p) &&
    powered (devices net) p (after f).
  Definition history net t f d x y :=
    exists z extra,
      ticks net (clocks t) clock_delay (stimulate [level f;d] x) z /\
      ticks net data (data_delay+extra) z y.
  Definition holds net t f d x :=
    (forall j w, j <= clock_delay ->
       ticks net (clocks t) j (stimulate [level f;d] x) w -> agrees w (keep f)) /\
    (forall z, ticks net (clocks t) clock_delay (stimulate [level f;d] x) z ->
       grounded (devices net) z (available t (level f)) /\
       forall j w, ticks net data j z w -> agrees w (keep f)).
  Definition obligation net t f d :=
    forall x, agrees x (before f) ->
      holds net t f d x /\
      forall y, history net t f d x y ->
        (known f = true -> isolated (devices net) y) /\
        grounded (devices net) y (after f).
  Lemma live net t f d x : exists y, history net t f d x y.
  Proof.
    destruct (Trajectory.total net (clocks t) clock_delay (stimulate [level f;d] x)) as [z T].
    destruct (Trajectory.total net data (data_delay+0) z) as [y Y].
    exists y,z,0. auto.
  Qed.
  Lemma pre net f d x : valid (before f) = true -> agrees x (before f) ->
    fits (stimulate [level f;d] x) (initial net f d).
  Proof.
    intros V X. apply seed_ok. intros i v I. apply in_app_or in I as [P|P].
    - exact (pinout _ _ i v P).
    - unfold valid in V. apply (proj1 (forallb_forall _ _)) with (x:=(i,v)) in V; [|exact P].
      apply Nat.leb_le in V. rewrite leaves; [now apply X|exact V].
  Qed.
  Theorem checked net t f d : check net t f d = true -> obligation net t f d.
  Proof.
    unfold check. rewrite !andb_true_iff. intros [[[[[[V C] K] U] R] S] P] x X.
    pose proof (pre net f d x V X) as I.
    split.
    - split.
      + exact (through_ok _ _ clock_delay _ _ _ I K).
      + intros z Z. pose proof (settling _ _ _ _ _ _ I Z) as J.
        split; [exact (powered_ok _ _ _ _ J C)|exact (through_more _ _ data_delay _ _ _ J U R)].
    - intros y [z [k [Z T]]].
      pose proof (settling _ _ _ _ _ _ I Z) as J.
      pose proof (reached_ok _ _ data_delay k _ _ _ J R T) as L.
      split; [|exact (powered_ok _ _ _ _ L P)].
      intro H. rewrite H in S. exact (safe_ok _ _ _ L S).
  Qed.
  Definition both (f:bool -> bool) := f false && f true.
  Lemma both_ok f : both f = true -> forall b, f b = true.
  Proof. unfold both. rewrite andb_true_iff. now intros [A B] [|]. Qed.
  Definition all net t :=
    both (fun d => check net t (unknown t d) d &&
        both (fun q => check net t (low t q d) d &&
                       check net t (high t q) d &&
                       check net t (hold t q) d)).
  Definition specification net t :=
    forall d, obligation net t (unknown t d) d /\
      forall q, obligation net t (low t q d) d /\
                obligation net t (high t q) d /\
                obligation net t (hold t q) d.
  Theorem stages net t : all net t = true -> specification net t.
  Proof.
    unfold all. intros H0 d. pose proof (both_ok _ H0 d) as H. apply andb_true_iff in H as [A B].
    split; [now apply checked|]. intro q. specialize (both_ok _ B q) as E.
    rewrite !andb_true_iff in E. destruct E as [[F C] D].
    split; [now apply checked|]. split; now apply checked.
  Qed.
End Latch.
