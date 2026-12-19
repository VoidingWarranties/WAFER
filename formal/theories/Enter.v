(* SPDX-License-Identifier: Apache-2.0 *)
(* One entry proof shared by initial invocation, ordinary calls and
   indirect calls. A long zero-fill may hit the last value slot. *)
From Sable Require Export Procedures Trail.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine Retire World.
Import Sable.Display.Display.
Module Enter.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module H:=History.
  Module Q:=Focus.
  Module W:=Within.
  Module P:=StackPut.
  Module F:=FrameClock.
  Module N0:=NativeCall.
  Module D:=Procedures.
  Module C:=ClearLocals.
  Definition full (s:file) := s CP=32767 \/ s SP=65535.
  Lemma unchanged m c d n :
    (forall j,j < c CP -> Snapshot.get (N0.after m c d n) 3 j=Snapshot.get m 3 j) /\
    (forall j,j<F.height c d -> Snapshot.get (N0.after m c d n) 2 j=Snapshot.get m 2 j).
  Proof.
    unfold N0.after,F.make. split;intros j Y;rewrite C.contents.
    - apply Snapshot.distinct. lia.
    - rewrite (proj2 (N.leb_gt _ _) Y). reflexivity.
  Qed.
  Lemma bound s d : backed s -> F.valid d -> F.height s d<=65535.
  Proof.
    intros B0 [_ [A _]]. pose proof (VariableClock.bounded _ B0) as S0.
    unfold F.height. destruct (_ =? 0);lia.
  Qed.
  Definition failed p m c out t n :=
    path (rom p) (mut p) m c n out t /\ scratch m out /\
    t State=number Halt /\ t Status=9 /\ (full c \/ full t).
  Record started {U} p (st:store_record U) m c fp r out t x n : Prop := {
    route:path (rom p) (mut p) m c n out t;
    running:Q.running p st out t x;
    frame:t FP=fp;
    bp:t BP=c CP+1;
    record:Snapshot.get out 3 (c CP)=Some (Trail.saved_pc c r);
    older:forall j,j < c CP -> Snapshot.get out 3 j=Snapshot.get m 3 j;
    lower:forall j,j<fp -> Snapshot.get out 2 j=Snapshot.get m 2 j
  }.
  Theorem enter {U} p (st:store_record U) m c vs r ts es d a z fp :
    objects p st m -> sync c m -> ordinary c -> c State=number Call ->
    D.body p (c Aux) (map typeof vs) r ts es d a z ->
    F.height c d=fp+H.len vs -> N0.arguments m fp vs ->
    exists n out t,(0<n)%nat /\
      (failed p m c out t n \/
       started p st m c fp r out t (D.start p vs ts r es a z) n).
  Proof.
    intros O J A K V E Y. pose proof V as [D0 Arg Ret Loc Entry Nonzero Seq _ _].
    pose proof (D.provided _ _ _ _ (layout _ _ _ O) D0) as M.
    rewrite D.argument_count in Arg.
    assert (First:F.first c d=fp) by (unfold F.first;rewrite E,Arg;unfold H.len;lia).
    pose proof (N0.enter (rom p) (mut p) m c d vs ts (inst p) a A K M Arg Loc Entry
      (Z.start _ _ _ _ Seq) Nonzero ltac:(now rewrite First)) as R.
    destruct (F.full c d) eqn:Full.
    - destruct R as [t [T0 [R S0]]]. exists 15%nat,m,t. split;[lia|]. left.
      split;[exact T0|]. split;[apply scratch_refl|]. split;[exact R|]. split;[exact S0|].
      left. left. unfold F.full in Full. apply orb_true_iff in Full.
      destruct Full as [H0|H0];[now apply N.eqb_eq|].
      rewrite andb_true_iff,negb_true_iff,N.eqb_neq,N.ltb_lt in H0.
      unfold F.height in E. rewrite (proj2 (N.eqb_neq _ _) (proj1 H0)) in E.
      unfold H.len in E. lia.
    - unfold N0.effect in R. cbv zeta in R.
      set (k:=C.count (F.height c d) (length ts)) in *.
      set (out:=N0.after m c d k) in *.
      destruct R as [t [T0 [Cp [Bp [Fp [Sp [[Pg Max] [Saved I]]]]]]]].
      exists (29+C.cost k)%nat,out,t. split;[lia|].
      pose proof (D.scratch_after m c d k) as Sc.
      destruct (C.fits _ _) eqn:G.
      + right. destruct I as [_ [At L]]. destruct (unchanged m c d k) as [Old Low].
        constructor.
        * exact T0.
        * split;[exact (objects_scratch _ _ _ _ O Sc)|].
          split;[exact (Q.limits _ _ _ _ J Pg Max Sc)|].
          exact (D.current _ _ _ _ _ _ _ _ _ _ _ V At Bp L).
        * lia.
        * lia.
        * unfold F.saved in Saved. now rewrite Ret in Saved.
        * exact Old.
        * intros. apply Low;lia.
      + left. split;[exact T0|]. split;[exact Sc|].
        destruct I as [R S0]. split;[exact R|]. split;[exact S0|]. right. right.
        pose proof (bound _ _ (proj1 A) (proj1 M)) as B0.
        unfold C.fits in G. apply N.leb_gt in G. unfold k,C.count in Sp.
        rewrite Nat.min_r in Sp by lia. rewrite N2Nat.id in Sp. lia.
  Qed.

  Lemma request p m s n c x args r d :
    W.request p m s n c x args r ->
    F.height c d=W.bound c x+H.len args /\
    N0.arguments m (W.bound c x) args.
  Proof.
    intros [[_ _ _ Live [Cp _] _ Sp V] _].
    rewrite app_length,rev_length,Nat2N.inj_add in Sp.
    assert (J:c SP=W.bound c x+H.len args) by (unfold W.bound,H.len;lia).
    split.
    - unfold F.height. rewrite Cp,(proj2 (N.eqb_neq _ _) Live). exact J.
    - apply (N0.order _ _ _ (Q.stack x)). now rewrite J in V.
  Qed.
  Lemma continued m out c t fp r p (U:Type) (st:store_record U) x n :
    started p st m c fp r out t x n -> forall s y cs,
    Q.waiting p m c y r -> fp=W.bound c y ->
    Trail.agrees p m s (Q.returns y) cs -> Pop.context s c ->
    Trail.agrees p out t r (Trail.Saved c y::cs).
  Proof.
    intros [_ _ Fp Bp R V L] s y cs A -> K Y.
    exact (Trail.push _ _ _ _ _ _ _ _ _ A K Y Fp Bp R V L).
  Qed.
End Enter.
