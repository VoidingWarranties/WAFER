(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals.
From WAFER Require Export Residual UnpackPair.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue.
(* Floating-point multiplication retains the high half of the product.
   After each step, (C+A*B)*d+r is the original full product. *)
Module ProductClock.
  Module P:=PackClock.
  Module R:=Residual.
  Module T:=Sticky.
  Module L:=UnpackPair.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition total (s:file) := s C+(if Stages.odd (s B) then s A else 0).
  Definition lost:=bor (rd Sticky) (Logic.atbit 0 U.total).
  Definition final:=both (put A (cat (cut 1 63 U.total) lost)) (Logic.ngoto Normal).
  Definition again:=Logic.seqp [put C (cut 1 64 U.total);put Sticky lost;put B (U.shr U.b);U.tick].
  Lemma clock s : running s Product -> floating (s Op)=true ->
    P.row s (if s Count =? 1 then final else again).
  Proof.
    intros G H r O X D. rewrite (Stages.once _ _ _ G O X D).
    change (Cycle.operation (number Product)) with U.product.
    unfold U.product,execute. rewrite !Cycle.if_run.
    change (compute (inv Logic.floating) s pins) with (1-compute Logic.floating s pins).
    rewrite (NumWords.fp _ (proj1 G)),H.
    change (compute (Logic.is U.n 1) s pins) with (flag (s Count =? 1)).
    rewrite truth_flag. destruct (s Count =? 1);reflexivity.
  Qed.
  Lemma limit s : s C<2^63 -> s A<2^63 -> total s<2^64.
  Proof. unfold total. destruct (Stages.odd (s B));lia. Qed.
  Lemma bit s z : running s Product -> s Sticky=flag z ->
    compute lost s pins=flag (z || R.odd (total s)).
  Proof.
    intros G H.
    change (N.lor (s Sticky) (field 0 1 (compute U.total s pins))=flag (z || R.odd (total s))).
    rewrite H,low,(Carry.product _ G). change (N.lor (flag z) (total s mod 2)=flag (z || R.odd (total s))).
    rewrite RoundBits.odd_bit,Addresses.or_flag. reflexivity.
  Qed.
  Definition batch (s:file):=s C+s A*s B.
  Lemma advance s :
    batch s=(total s/2+s A*(s B/2))*2+total s mod 2.
  Proof.
    pose proof (Stages.parity (s B)) as J.
    pose proof (N.div_mod (total s) 2 ltac:(lia)) as K.
    unfold batch,total in *. destruct (Stages.odd (s B));cbn [flag] in *;nia.
  Qed.
  Lemma last s : s B<2 -> batch s=total s.
  Proof.
    intro L0. pose proof (Stages.parity (s B)) as J.
    rewrite N.div_small in J by assumption. unfold batch,total.
    destruct (Stages.odd (s B));cbn [flag] in *;nia.
  Qed.
  Record live (s:file) (n:nat) w b k x d r:Prop:={
    active:P.active s Product w b (s A) k;
    valid:s A<2^63;
    small:s C<2^63;
    mult:s B<2^(N.of_nat n+1);
    count:s Count=N.of_nat n+1;
    sticky:s Sticky=flag (R.nz r);
    bounded:r<d;
    product:x=batch s*d+r
  }.

  Lemma next s n w b k x d r :
    live s (S n) w b k x d r ->
    live (step s) n w b k x (2*d) (total s mod 2*d+r).
  Proof.
    intros [G A0 C0 B0 H Z D V]. pose proof (P.live _ _ _ _ _ _ G) as U0.
    pose proof (clock _ U0 (P.fp _ _ _ _ _ _ G)) as J.
    rewrite Nat2N.inj_succ in H,B0. rewrite (proj2 (N.eqb_neq (s Count) 1) ltac:(lia)) in J.
    pose proof (limit _ C0 A0) as K.
    assert (TA:step s A=s A) by (P.field_clock J).
    assert (TB:step s B=s B/2) by (P.field_clock J;exact (Stages.shr _ _ (proj1 U0))).
    assert (TC:step s C=total s/2).
    { P.field_clock J. change (compute U.total s pins/2 mod 2^64=total s/2).
      rewrite (Carry.product _ U0). apply N.mod_small. change (total s/2<2^64).
      apply N.Div0.div_lt_upper_bound;lia. }
    pose proof (N.mod_lt (total s) 2 ltac:(lia)) as M.
    constructor.
    - rewrite TA. eapply P.advance;[exact G|discriminate| | | | |];P.field_clock J;
        destruct G;try assumption. exact (proj2 (proj2 (proj2 U0))).
    - lia.
    - rewrite TC. apply N.Div0.div_lt_upper_bound;lia.
    - rewrite TB. apply N.Div0.div_lt_upper_bound.
      replace (N.succ (N.of_nat n)+1) with (N.succ (N.of_nat n+1)) in B0 by lia.
      now rewrite N.pow_succ_r' in B0.
    - P.field_clock J. change (compute (Logic.dec U.n) s pins=N.of_nat n+1).
      rewrite (Stages.tick _ (proj1 U0) ltac:(lia)). lia.
    - P.field_clock J. rewrite (R.join _ _ _ D). exact (bit _ _ U0 Z).
    - nia.
    - unfold batch. rewrite TA,TB,TC,V,advance. ring.
  Qed.
  Lemma finish s w b k x d r :
    live s 0 w b k x d r ->
    let u:=R.collect (total s) (R.nz r) in
    P.active (step s) Normal w b u k /\ R.agrees u x d.
  Proof.
    intros [G A0 C0 B0 H Z D V] u. pose proof (P.live _ _ _ _ _ _ G) as U0.
    pose proof (clock _ U0 (P.fp _ _ _ _ _ _ G)) as J. rewrite H in J.
    change (P.row s final) in J.
    split.
    - eapply P.advance;[exact G|discriminate| | | | |];P.field_clock J;
        destruct G;try assumption.
      change (compute U.total s pins/2 mod 2^63*2+compute lost s pins=u).
      rewrite (bit _ _ U0 Z),(Carry.product _ U0).
      rewrite N.mod_small;[reflexivity|]. apply N.Div0.div_lt_upper_bound.
      exact (limit _ C0 A0).
    - apply R.view;[rewrite V,last by exact B0;reflexivity|exact D].
  Qed.
  Theorem iterate n s w b k x d r :
    live s n w b k x d r ->
    exists t u, moves s (n+1) t /\ P.active t Normal w b u k /\ R.agrees u x (2^N.of_nat n*d).
  Proof.
    revert s d r. induction n as [|n IH];intros s d r H;
      pose proof (tick (fire _ _ (P.live _ _ _ _ _ _ (active _ _ _ _ _ _ _ _ H)))) as V.
    - exists (step s),(R.collect (total s) (R.nz r)). split;[assumption|].
      change (2^N.of_nat 0) with 1. rewrite N.mul_1_l. exact (finish _ _ _ _ _ _ _ H).
    - destruct (IH _ _ _ (next _ _ _ _ _ _ _ _ H)) as [t [u [Q [Z K]]]].
      exists t,u. split;[exact (then_ V Q)|]. split;[assumption|].
      rewrite Nat2N.inj_succ,N.pow_succ_r'. replace (2*2^N.of_nat n*d) with
        (2^N.of_nat n*(2*d)) by ring. exact K.
  Qed.

  Theorem product_loop s w b i j :
    L.initial s w b true (i+j) -> Unpack.top (s A) -> Unpack.top (s B) ->
    exists t u, moves s 63 t /\ P.active t Normal w b u (i+j) /\
      2^61<=u /\ T.models 2 u (i+j) (T.real (s A) i * T.real (s B) j)%R.
  Proof.
    intros [G [Z [D V]]] [HA LA] [HB LB].
    assert (X:live s 62 w b (i+j) (s A*s B) 1 0).
    { constructor;try assumption;try reflexivity;try (rewrite Z;reflexivity);
        [rewrite D;reflexivity|unfold batch;rewrite D;ring]. }
    destruct (iterate _ _ _ _ _ _ _ _ X) as [t [u [Q [Y0 H]]]].
    rewrite N.mul_1_r in H. change (2^N.of_nat 62) with (2^62) in H.
    exists t,u. split;[exact Q|]. split;[exact Y0|]. split.
    - exact (R.bound _ _ _ H ltac:(nia)).
    - rewrite <-R.product. exact (R.model _ _ _ _ H ltac:(lia)).
  Qed.
End ProductClock.
