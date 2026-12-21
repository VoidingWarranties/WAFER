(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals Psatz.
From Flocq Require Import Core.Core IEEE754.Binary.
From WAFER Require Export FloatReal.
Import FloatIssue.
Module IntegralReal.
  Module F0:=Wasm_float.Float32.
  Module Q:=Nearest.
  Module T:=Sticky.
  Module R0:=FloatReal.
  Inductive mode:=down|up|even.
  Inductive operation:=ceil_|floor_|trunc_|nearest_.
  Definition direction d (b:bool):=match d with
    |ceil_=>if b then down else up
    |floor_=>if b then up else down
    |trunc_=>down|nearest_=>even end.
  Definition code d:N:=match d with ceil_=>2|floor_=>3|trunc_=>4|nearest_=>5 end.
  Definition kind d:=Unop_f (match d with ceil_=>UOF_ceil|floor_=>UOF_floor|
                               trunc_=>UOF_trunc|nearest_=>UOF_nearest end).
  Definition whole d:=match d with down=>Zfloor|up=>Zceil|even=>ZnearestE end.
  Definition ratio d:=match d with
    down=>F0.div_down|up=>F0.div_up|even=>F0.div_near end.
  Local Open Scope R_scope.
  Lemma integral d z : whole d (IZR z)=z.
  Proof.
    destruct d;[apply Zfloor_IZR|apply Zceil_IZR|].
    unfold whole,Znearest. now rewrite Zfloor_IZR,Zceil_IZR;destruct (Rcompare (IZR z-IZR z) (/2)),(negb (Z.even z)).
  Qed.
  Definition adjust d x q:=match d with
    |down=>false
    |up=>negb (Req_bool x (IZR q))
    |even=>Q.choose (Rcompare (x-IZR q) (/2)) q end.
  Lemma formula d x q : IZR q<=x<IZR (q+1) ->
    whole d x=(q+Z.of_N (Words.flag (adjust d x q)))%Z.
  Proof.
    intro H. destruct d.
    -
      transitivity q;[exact (Zfloor_imp q x H)|symmetry;exact (Z.add_0_r q)].
    - unfold whole,adjust. destruct (Req_bool_spec x (IZR q)) as [E|E].
      + rewrite E,Zceil_IZR. symmetry;exact (Z.add_0_r q).
      + change (Zceil x=(q+1)%Z). apply Zceil_imp. rewrite minus_IZR,plus_IZR.
        rewrite plus_IZR in H. lra.
    - apply Q.one_step. exact H.
  Qed.
  Lemma divide d a b :
    (0<b)%Z -> (b=2*(b/2))%Z ->
    whole d (IZR a/IZR b)=ratio d a b.
  Proof.
    intros L E. pose proof (Z.div_mod a b ltac:(lia)) as D.
    pose proof (Z.mod_pos_bound a b L) as H.
    set (q:=(a/b)%Z) in *. set (r:=(a mod b)%Z) in *.
    assert (B0:0<IZR b) by (apply IZR_lt;lia).
    assert (U:0<=IZR r<IZR b) by (split;[apply IZR_le|apply IZR_lt];lia).
    assert (X:IZR a/IZR b=IZR q+IZR r/IZR b).
    { rewrite D,plus_IZR,mult_IZR. field. lra. }
    assert (M:IZR q<=IZR a/IZR b<IZR (q+1)).
    { rewrite X,plus_IZR. assert (IZR r/IZR b*IZR b=IZR r) by (field;lra).
      split;apply Rmult_le_reg_r with (IZR b) || apply Rmult_lt_reg_r with (IZR b);nra. }
    rewrite (formula d _ _ M).
    assert (Z0:Req_bool (IZR a/IZR b) (IZR q)=Zeq_bool r 0).
    { destruct (Req_bool_spec (IZR a/IZR b) (IZR q)) as [G|G];
        pose proof (Zeq_bool_if r 0) as K;destruct (Zeq_bool r 0);try reflexivity.
      - exfalso. apply K,eq_IZR. assert (IZR r/IZR b*IZR b=IZR r) by (field;lra). nra.
      - rewrite K in X. exfalso. apply G. rewrite X. unfold Rdiv. ring. }
    assert (J:Rcompare (IZR a/IZR b-IZR q) (/2)=(r ?= b/2)%Z).
    { rewrite <-(Rcompare_mult_r (IZR b)) by exact B0.
      replace ((IZR a/IZR b-IZR q)*IZR b) with (IZR r) by (rewrite X;field;lra).
      replace (/2*IZR b) with (IZR (b/2)) by
        (rewrite E at 2;rewrite mult_IZR;field).
      apply Rcompare_IZR. }
    destruct d;cbv beta iota zeta delta [ratio F0.div_near F0.div_up F0.div_down adjust];fold q r;rewrite ?Z0,?J;try (destruct (Zeq_bool r 0);cbn [negb Words.flag];lia).
    destruct (Z.compare_spec r (b/2)) as [A0|A0|A0];
      unfold Z.gtb,Z.ltb,Zeq_bool,Q.choose;
      destruct (Z.compare_spec r 0),(Z.compare_spec r (b/2));try lia;
      rewrite <-?Z.negb_even;destruct (Z.even q);cbn [negb Words.flag];lia.
  Qed.

  Definition count w d (a:W.t w) :=
    let p:=ratio (direction d false) in
    let n:=ratio (direction d true) in
    match w as t return W.t t->option Z with
      true=>Wasm_float.Float64.ZofB_param p n | false=>F0.ZofB_param p n end a.
  Definition magnitude w d a:=whole (direction d (W.sign w a)) (R0.mag w a).
  Lemma twice p : (0<2^Z.pos p)%Z /\ (2^Z.pos p=2*(2^Z.pos p/2))%Z.
  Proof.
    split;[apply Z.pow_pos_nonneg;lia|].
    replace (Z.pos p) with (Z.succ (Z.pos p-1)) by lia. rewrite Z.pow_succ_r by lia.
    rewrite (Z.mul_comm 2 (2^(Z.pos p-1))),Z.div_mul by lia. ring.
  Qed.
  Lemma real_pos m e d :
    whole d (IZR (Z.pos m)*T.pow (Z.pos e))=(Z.pos m*Z.pow_pos radix2 e)%Z.
  Proof.
    replace (T.pow (Z.pos e)) with (IZR (Z.pow_pos radix2 e))
      by (rewrite Z.pow_pos_fold,IZR_Zpower by lia;reflexivity).
    rewrite <-mult_IZR. apply integral.
  Qed.
  Lemma real_neg m e d :
    whole d (IZR (Z.pos m)*T.pow (Z.neg e))=ratio d (Z.pos m) (Z.pow_pos radix2 e).
  Proof.
    rewrite Z.pow_pos_fold. change (T.pow (Z.neg e)) with (bpow radix2 (- Z.pos e)).
    rewrite bpow_opp,<-IZR_Zpower by lia. apply divide;apply twice.
  Qed.
  Lemma integer w b m e p d :
    count w d (W.finite w b m e p)=
    Some (SpecFloat.cond_Zopp b (magnitude w d (W.finite w b m e p))).
  Proof.
    unfold magnitude,R0.mag. rewrite R0.initial by reflexivity. rewrite R0.abs.
    change (W.sign w (W.finite w b m e p)) with b.
    destruct e as [|e|e].
    - change (T.pow 0) with 1. rewrite Rmult_1_r,integral. destruct w;reflexivity.
    - rewrite real_pos. destruct b.
      + change (SpecFloat.cond_Zopp true (Z.pos m*Z.pow_pos radix2 e)) with
          (-(Z.pos m*Z.pow_pos radix2 e))%Z.
        rewrite <-Z.mul_opp_l. destruct w;reflexivity.
      + destruct w;reflexivity.
    - rewrite real_neg. destruct w,b;reflexivity.
  Qed.
  Lemma is_whole w b m e p d :
    (0<=e)%Z ->
    R0.mag w (W.finite w b m e p)=IZR (magnitude w d (W.finite w b m e p)).
  Proof.
    intro H. unfold magnitude,R0.mag. rewrite R0.initial by reflexivity. rewrite R0.abs.
    replace (T.pow e) with (IZR (radix2^e)) by (rewrite IZR_Zpower by exact H;reflexivity).
    now rewrite <-mult_IZR,integral.
  Qed.

  Definition small d x := match d with
    | down=> x<1 | up=>False | even=>x<=/2 end.
  Lemma amounts d x : 0<x ->
    (0<=whole d x)%Z /\ (whole d x=0%Z <-> small d x).
  Proof.
    intro H. pose proof (Zceil_ub x) as U. pose proof (Zfloor_ub x) as M.
    assert (X:(0<Zceil x)%Z) by (apply lt_IZR;lra).
    assert (Y:(0<=Zfloor x)%Z) by (
      assert (Z:(-1<Zfloor x)%Z) by (apply lt_IZR;lra);lia).
    destruct d;cbn [whole small].
    - split;[exact Y|]. split;[intro E;rewrite E in M;lra|intro E;apply Zfloor_imp;change (0<=x<1);lra].
    - split;[lia|]. split;[lia|tauto].
    - destruct (Rle_lt_dec 1 x) as [P|P].
      + assert (A:(1<=Zfloor x)%Z).
        { destruct (Z_lt_ge_dec (Zfloor x) 1) as [D|D];[|lia].
          replace (Zfloor x) with 0%Z in M by lia. lra. }
        destruct (Znearest_DN_or_UP (fun z=>negb (Z.even z)) x) as [->| ->];split;[lia| |lia|];
          split;try lia;lra.
      + rewrite (Q.one_step x 0 ltac:(change (0<=x<1);lra)).
        destruct (Rcompare_spec (x-0) (/2));cbn [Q.choose Words.flag Z.odd];
          split;try lia;split;try lia;lra.
  Qed.
End IntegralReal.
