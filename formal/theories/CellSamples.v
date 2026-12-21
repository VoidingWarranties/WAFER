(* SPDX-License-Identifier: Apache-2.0 *)
(* A waveform for an individual network. No Boolean truth table appears
   in the switch trace. Clocked traces carry the final node charges from
   one pulse to the next. The initial Q bit is unconstrained. *)
From WAFER Require Export SignalOrder DeviceContracts.
From Coq Require Import List Bool Lia Uint63.
Import ListNotations CellLogic.
Module CellSamples.
  Import Switch SignalOrder.
  Local Open Scope uint63_scope.
  Local Notation circuit:=Spice.network.
  Definition pins (s:levels) d:=map s (args d).
  Definition attached e d c (s:levels) (y:charge):=match e with
    | Passive=>True
    | _=>s (dest d)=y (Spice.port c) end.
  Definition rest c d s:=
    exists x y extra,
      Settled.agrees x (StaticCell.supply_inputs (pins s d)) /\
      ticks (circuit c) (StaticCell.internal (length (args d)))
        (StaticCell.delay+extra)%nat x y /\ attached (behavior d) d c s y.
  Definition stable c d:=
    StaticCell.contract (circuit c) (length (args d)) (Spice.port c) (behavior d).
  Lemma stable_sample c d s:stable c d ->
    forall x y extra,Settled.agrees x (StaticCell.supply_inputs (pins s d)) ->
      ticks (circuit c) (StaticCell.internal (length (args d)))
        (StaticCell.delay+extra)%nat x y ->
      isolated (devices (circuit c)) y /\
      Settled.grounded (devices (circuit c)) y
        (StaticCell.value (behavior d) (pins s d) (Spice.port c)).
  Proof. intros H x y k. exact (H (pins s d) x y k (map_length _ _)). Qed.
  Lemma head (s:levels) xs:s 0=false -> hd false (map s xs)=s (hd 0 xs).
  Proof. intros H. destruct xs;[symmetry;exact H|reflexivity]. Qed.
  Lemma equivalent c d s y:behavior d<>Rising -> s 0=false ->
    Settled.grounded (devices (circuit c)) y (StaticCell.value (behavior d) (pins s d) (Spice.port c)) ->
    forall f,attached (behavior d) d c s y <-> satisfies f s d.
  Proof.
    intros B G U f. unfold attached,satisfies. destruct (behavior d) as [| | |p];try contradiction;[tauto|..].
    - rewrite (proj1 (U _ _ (or_introl eq_refl))). unfold pins. now rewrite head.
    - rewrite (proj1 (U _ _ (or_introl eq_refl))). reflexivity.
  Qed.
  Lemma static c d s f:behavior d<>Rising -> stable c d -> s 0=false ->
    (rest c d s <-> satisfies f s d).
  Proof.
    intros B K G. split.
    - intros [x [y [k [X [R A]]]]].
      exact (proj1 (equivalent _ _ _ _ B G (proj2 (stable_sample c d s K x y k X R)) f) A).
    - intro H. set (x:=StaticCell.stimulate (pins s d) (fun _=>false)).
      destruct (Trajectory.total (circuit c) (StaticCell.internal (length (args d)))
        (StaticCell.delay+0)%nat x) as [y Y].
      pose proof (StaticCell.pinout (pins s d) (fun _=>false)) as X.
      exists x,y,O. split;[exact X|]. split;[exact Y|].
      exact (proj2 (equivalent _ _ _ _ B G (proj2 (stable_sample c d s K x y O X Y)) f) H).
  Qed.
  (* One setup window, one rising edge, then any finite number of
     changes of the data input while the clock remains high. *)
  Inductive pulse n t b x:charge->Prop:=
    | edge h y:Capture.run n t (Capture.Pulse b h) x y -> pulse n t b x y
    | change h y z:pulse n t b x y -> Capture.run n t (Capture.Hold h) y z -> pulse n t b x z.
  Lemma exists_pulse n t b x:exists y,pulse n t b x y.
  Proof.
    destruct (Capture.live n t false b x) as [z Z].
    destruct (Capture.live n t true b z) as [y Y].
    exists y. eapply edge with b. exists z. now split.
  Qed.
  Lemma captured n t b x y:Latch.specification n t -> pulse n t b x y ->
    Capture.sample n t b y.
  Proof.
    intros H P. induction P as [h v A|h v w Q I A].
    - exact (Capture.initialize _ _ H b h x v A).
    - exact (Capture.preserve _ _ H b (Capture.Hold h) v w I A).
  Qed.
  Lemma bit n t b y:Capture.sample n t b y ->
    y (Latch.output t)=b /\ drives (devices n) y b (Latch.output t).
  Proof. intros [_ G]. apply G. cbn [Latch.captured Latch.master Latch.slave app In]. auto 6. Qed.
  Definition data d (s:levels):=s (nth 1 (args d) 0).
  Inductive waves n t d:bool->charge->list levels->Prop:=
    | stop b x:waves n t d b x []
    | step b x (s:levels) tail y:s (dest d)=b -> pulse n t (data d s) x y ->
        waves n t d (y (Latch.output t)) y tail ->
        waves n t d b x (s::tail).
  Fixpoint register d b (ss:list levels):Prop:=match ss with
    | []=>True
    | s::tail=>s (dest d)=b /\ register d (data d s) tail end.
  Lemma timed n t d b x ss:Latch.specification n t ->
    (waves n t d b x ss <-> register d b ss).
  Proof.
    intro H. split.
    - induction 1 as [b x|b x s tail y Q P _ IH];[exact I|].
      cbn [register]. split;[exact Q|].
      now rewrite (proj1 (bit _ _ _ _ (captured _ _ _ _ _ H P))) in IH.
    - revert x b. induction ss as [|s ss IH];intros x b K;[constructor|].
      destruct K as [B T]. destruct (exists_pulse n t (data d s) x) as [y P].
      eapply step;[exact B|exact P|]. apply IH.
      now rewrite (proj1 (bit _ _ _ _ (captured _ _ _ _ _ H P))).
  Qed.
  Definition digital d (q:levels) ss:=match behavior d with
    | Rising=>register d (q (slot d)) ss
    | _=>Forall (fun s=>satisfies q s d) ss end.
  Definition actual c d (q:levels) ss:=match behavior d with
    | Rising=>exists t x,DeviceContracts.storage c=Some t /\
        waves (circuit c) t d (q (slot d)) x ss
    | _=>Forall (rest c d) ss end.
  Definition aligned m d:=Format.function m=behavior d /\
    length (Format.inputs m)=length (args d).
  Lemma ordinary c d q ss:behavior d<>Rising -> stable c d ->
    Forall fixed ss ->
    (Forall (rest c d) ss <-> Forall (fun s=>satisfies q s d) ss).
  Proof.
    intros B S G. rewrite !Forall_forall. split;intros H i I;
      apply (static c d i q B S (proj1 (proj1 (Forall_forall _ _) G i I))),H,I.
  Qed.
  Theorem network m c d q ss:aligned m d -> DeviceContracts.models m c ->
    Forall fixed ss -> (actual c d q ss <-> digital d q ss).
  Proof.
    intros [E L] H W. unfold DeviceContracts.models in H. rewrite E,L in H.
    destruct (behavior d) as [| | |f] eqn:D.
    3:{ unfold actual,digital. rewrite D.
        destruct H as [t [A [_ [_ [_ [S _]]]]]]. rewrite A. split.
        - intros [u [x [K P]]]. injection K as <-.
          exact (proj1 (timed _ _ _ _ _ _ S) P).
        - intro R. exists t,(fun _=>false). split;[reflexivity|]. now apply timed. }
    all:unfold actual,digital;rewrite D;apply ordinary;
        [congruence|unfold stable;now rewrite D|exact W].
  Qed.
End CellSamples.
