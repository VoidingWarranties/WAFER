(* SPDX-License-Identifier: Apache-2.0 *)
(* Constants are values in WasmCert. Fetching one is a stuttering
   reduction that moves its original encoding to a live stack slot. *)
From Sable Require Export StackPut.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Retire.
Module Constants.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module P:=StackPut.
  Module W:=WasmWord.
  Definition int_op (w:bool) := if w then 66 else 65.
  Definition immediate (w:bool) := if w then Logic.y else Logic.pad 32 Logic.Bus.idx.
  Theorem integer rom mut snap s a base vs w b z c :
    at_pc rom snap s a base vs -> Reader.byte a=Some (int_op w,b) ->
    Reader.leb true (W.width w) b=Some (z,c) ->
    exists es,LebRun.stream b c es /\
      P.retire rom mut snap s base vs (Prefix.cost es) c (W.pack w z).
  Proof.
    intros O B0 L. assert (D:LebRun.reads (int_op w) b=Some (z,c)) by (destruct w;exact L).
    destruct (P.leb rom mut snap _ _ _ _ _ _ _ _ O B0 ltac:(destruct w;reflexivity) D)
      as [es [t [G [Q [K [Y0 X]]]]]].
    exists es. split;[exact G|].
    apply (P.retire_value _ _ _ _ _ _ _ _ _ _ (immediate w) _ Q);
      try discriminate;try reflexivity.
    - intro r. rewrite (Dispatch.engine _ _ (P.phase_is _ _ _ _ _ _ _ _ _ _ Q)),K.
      destruct w;reflexivity.
    - rewrite W.raw_pack. destruct w;[exact Y0|exact X].
  Qed.
  Lemma bytes n a xs b :
    Reader.many n Reader.byte a=Some (xs,b) ->
    Reader.rest a=xs++Reader.rest b /\ length xs=n /\
    Reader.pc b=Reader.pc a+N.of_nat n /\ Transactions.unpack xs<Octets.radix n.
  Proof.
    revert a xs. induction n as [|n IH];intros a xs E.
    - change (Some ([],a)=Some (xs,b)) in E. inversion E;subst. now rewrite N.add_0_r.
    - cbn [Reader.many] in E. unfold Reader.bind in E. destruct (Reader.byte a) as [[x t]|] eqn:B0;[|discriminate].
      destruct (Reader.many n Reader.byte t) as [[ys u]|] eqn:M;[|discriminate].
      inversion E;subst. destruct (IH _ _ M) as [H [L [P K]]].
      destruct a as [pc [|z zs]];[discriminate|]. cbn [Reader.byte Reader.rest] in B0.
      destruct (z <? 256) eqn:F;[|discriminate]. apply N.ltb_lt in F.
      inversion B0;subst t z. cbn [Reader.rest Reader.pc] in *. split;[now rewrite H|].
      cbn [length Transactions.unpack]. unfold Octets.radix in *.
      rewrite Nat2N.inj_succ,N.pow_succ_r by lia. split;[now rewrite L|]. split;lia.
  Qed.
  Lemma literal rom n a xs b :
    CodePort.valid rom a -> Reader.many n Reader.byte a=Some (xs,b) ->
    CodePort.valid rom b /\ Reader.pc b=Reader.pc a+N.of_nat n /\
    Snapshot.code_at rom (Reader.pc a) n=Some (Transactions.unpack xs) /\
    Transactions.unpack xs<Octets.radix n.
  Proof.
    intros [U V R] E. destruct (bytes _ _ _ _ E) as [G [L [P T]]].
    rewrite G in R. assert (B:Reader.pc b<=N.of_nat (length rom)).
    { pose proof (f_equal (@length N) R) as H. rewrite skipn_length,app_length in H. lia. }
    split.
    - constructor;[exact U|exact B|].
      rewrite P,N2Nat.inj_add,Nat2N.id,(Nat.add_comm _ n),<-skipn_skipn,R.
      rewrite <-L,skipn_app,skipn_all,Nat.sub_diag. reflexivity.
    - split;[exact P|]. split;[|exact T].
      unfold Snapshot.code_at. rewrite (proj2 (N.leb_le (Reader.pc a+N.of_nat n) (N.of_nat (length rom))) ltac:(lia)),R.
      rewrite <-L,firstn_app,firstn_all,Nat.sub_diag,app_nil_r. reflexivity.
  Qed.

  Definition fp_op (w:bool) := if w then 68 else 67.
  Definition size (w:bool) := if w then 8%nat else 4%nat.
  Definition header (w:bool) := if w then 113 else 49.
  Definition floating (w:bool) x :=
    if w then VAL_float64 (Float.of_bits (Int64.repr (Z.of_N x)))
    else VAL_float32 (Float32.of_bits (Int.repr (Z.of_N x))).
  Lemma raw w x : x<Octets.radix (size w) -> Linear.raw (floating w x)=x.
  Proof.
    intro H. unfold Linear.raw, floating. destruct w;cbn [Linear.unsigned].
    - change (x<2^64) in H. rewrite Float.to_of_bits,Int64.unsigned_repr;[apply N2Z.id|].
      change (0<=Z.of_N x<=2^64-1)%Z. lia.
    - change (x<2^32) in H. rewrite Float32.to_of_bits,Int.unsigned_repr;[apply N2Z.id|].
      change (0<=Z.of_N x<=2^32-1)%Z. lia.
  Qed.
  Lemma float_start rom u w b :
    Prefix.sees rom u (fp_op w) b ->
    launched (step u) (header w) (u PC) Push /\
    step u PC=clip 32 (u PC+N.of_nat (size w)) /\ CodePort.context u (step u).
  Proof.
    intro V.
    assert (K:Choice.classify (fp_op w)=Choice.Float) by (destruct w;reflexivity).
    assert (E:compute Logic.Bus.byte u pins=fp_op w).
    { change (field 0 8 (u Data)=fp_op w).
      rewrite (Prefix.data _ _ _ _ V). destruct w;reflexivity. }
    assert (D:forall r,observation r=false -> r<>Done ->
      step u r=execute (Choice.patch_for Choice.Float) u pins r)
      by (intros;apply (Prefix.clock _ _ _ _ _ _ V K);assumption).
    split.
    - unfold launched. repeat split;rewrite D by (try discriminate;reflexivity);try reflexivity.
      change ((if truth (flag (compute Logic.Bus.byte u pins =? 67)) then 3 else 7)*16+1=header w).
      rewrite E. destruct w;reflexivity.
    - split.
      + rewrite D by (try discriminate;reflexivity).
        change (clip 32 (u PC+(if truth (flag (compute Logic.Bus.byte u pins =? 67))
          then 4 else 8))=clip 32 (u PC+N.of_nat (size w))).
        rewrite E. destruct w;reflexivity.
      + intros r R. apply (Prefix.preserve _ _ _ _ _ _ V K);destruct r;try discriminate;reflexivity.
  Qed.

  Theorem float rom mut snap s a base vs w b xs c :
    at_pc rom snap s a base vs -> Reader.byte a=Some (fp_op w,b) ->
    Reader.many (size w) Reader.byte b=Some (xs,c) ->
    P.retire rom mut snap s base vs 28 c (floating w (Transactions.unpack xs)).
  Proof.
    intros A0 E X. destruct (P.decoded rom mut snap _ _ _ _ _ _ A0 E)
      as [u [[T O D R G [B0 K] L U] V]].
    destruct (float_start _ _ _ _ V) as [H [Y0 F]].
    destruct (literal _ _ _ _ _ B0 X) as [C0 [M [J B1]]].
    assert (I:ordinary (step u)) by (apply normal;[exact O|rewrite D;discriminate]).
    set (q:=Command 1 (u PC) (size w) false).
    assert (Z:Peripheral.read (Snapshot.closed rom mut) snap q=Some (snap,Transactions.unpack xs)).
    { change (option_map (fun v=>(snap,v)) (Snapshot.code_at rom (u PC) (size w))=
        Some (snap,Transactions.unpack xs)). now rewrite K,J. }
    destruct (receiving _ _ _ _ _ I H ltac:(destruct w;reflexivity) _ _ _ q
      ltac:(destruct w;reflexivity) ltac:(destruct w;reflexivity) Z B1) as [G0 [P0 [S0 A1]]].
    set (t:=StackPort.loaded u (Transactions.unpack xs)).
    assert (W0:CodePort.context u t) by
      (intros r U0;rewrite <-(F r U0);destruct r;try discriminate;reflexivity).
    assert (W1:P.pending rom mut snap s base vs 28 t c Push).
    { constructor.
      - exact (join _ _ _ _ _ _ _ _ _ _ T
          (omit _ _ _ _ _ _ _ _ (Path.compose (pulse _ _ _ _ D eq_refl ltac:(discriminate)) G0))).
      - exact P0.
      - exact S0.
      - exact R.
      - exact (Pop.trans _ _ _ G (Pop.basic _ _ W0)).
      - split;[exact C0|]. change (step u PC=Reader.pc c). rewrite Y0,K,<-M.
        apply N.mod_small. pose proof (CodePort.limit _ _ C0). pose proof (CodePort.size_ok _ _ C0).
        change (Reader.pc c<2^32). lia.
      - now rewrite (W0 SP eq_refl).
      - now rewrite (W0 SP eq_refl). }
    apply (P.retire_value _ _ _ _ _ _ _ _ _ _ _ _ W1
      ltac:(discriminate) eq_refl ltac:(discriminate) (P.pushed t S0)).
    rewrite raw by exact B1. exact A1.
  Qed.
End Constants.
