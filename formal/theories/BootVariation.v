(* SPDX-License-Identifier: Apache-2.0 *)
(* Vary part of the sealed input. The private stack, journal, report,
   loader result, command stream and active cycle count are unchanged
   when the read footprint check succeeds. *)
From Sable Require Export BootCases Footprint.
From Coq Require Import List NArith Lia Bool.
Import ListNotations Snapshot Footprint.
Module BootVariation.
  Local Open Scope N_scope.
  Local Notation len:=Declarations.len.
  Local Opaque BootSeed.file BootSeed.device BootSource.rom BootSeed.desc BootSeed.tags.
  Lemma push lo hi pre m s:agrees lo hi m s -> agrees lo hi (pre++m) (pre++s).
  Proof. induction pre as [|[[r a] v] pre IH];[auto|]. cbn [app]. intro. now apply put_same,IH. Qed.
  Lemma vector lo hi r a xs m s:agrees lo hi m s ->
    agrees lo hi (Rows.vector r a xs m) (Rows.vector r a xs s).
  Proof. revert a. induction xs;intros;[auto|]. cbn [Rows.vector]. now apply put_same,IHxs. Qed.
  Lemma labels lo hi xs m s:agrees lo hi m s ->
    agrees lo hi (Rows.labels xs m) (Rows.labels xs s).
  Proof.
    induction xs as [|[[k d] e] xs IH];[auto|].
    cbn [Rows.labels]. intro. now apply put_same,IH.
  Qed.
  Lemma prefix lo hi b args m s:agrees lo hi m s ->
    agrees lo hi (BootSeed.prefix b args m) (BootSeed.prefix b args s).
  Proof. intro. unfold BootSeed.prefix. now apply put_same,put_same,vector,vector,vector,vector,vector,labels. Qed.
  Lemma outside a xs m r j:r<>4 \/ j<a \/ a+len xs<=j ->
    get (Rows.sparse a xs++m) r j=get m r j.
  Proof.
    revert a. unfold len. induction xs as [|x xs IH];intros a E;[reflexivity|].
    cbn [Rows.sparse]. cbn [length] in E. destruct (x=?0).
    - apply IH. lia.
    - change (get (put (Rows.sparse (a+1) xs++m) 4 a x) r j=get m r j).
      rewrite distinct by lia. apply IH. lia.
  Qed.
  Lemma changed a xs ys tail:len xs=len ys ->
    agrees a (a+len xs) (Rows.sparse a xs++tail) (Rows.sparse a ys++tail).
  Proof. intros E r j H. rewrite !outside by lia. reflexivity. Qed.
  Definition low pre:=BootMemory.low+@len N pre.
  Definition high pre xs:=low pre+@len N xs.
  Lemma initial pre xs ys rest n cat:len xs=len ys ->
    agrees (low pre) (high pre xs) (BootSeed.seed (pre++xs++rest) n cat)
                              (BootSeed.seed (pre++ys++rest) n cat).
  Proof.
    intro E. unfold BootSeed.seed,BootSeed.build.
    assert (H:len (pre++xs++rest)=len (pre++ys++rest)).
    { unfold len in *. rewrite !app_length. lia. }
    unfold BootLaunch.arguments. rewrite H. apply prefix.
    unfold BootSparse.heap. rewrite !BootSparse.glued,E. rewrite <-!app_assoc.
    apply push,push. unfold low,high. apply changed. exact E.
  Qed.
  Lemma copied lo hi m s a n:agrees lo hi m s ->
    a+4*N.of_nat n<=lo \/ hi<=a ->
    CaptureLog.copied m a n=CaptureLog.copied s a n.
  Proof.
    intros H. revert a. induction n;intros a W;[reflexivity|].
    cbn [CaptureLog.copied]. rewrite IHn by lia.
    rewrite !(same_data lo hi m s _ _ H) by lia. reflexivity.
  Qed.
  Lemma equal lo hi z t:BootMemory.low<=lo -> hi<=BootMemory.journal ->
    Correspondence.same (agrees lo hi) z t -> CaptureLog.direct z=CaptureLog.direct t.
  Proof.
    intros A B [V [K _]].
    enough (W:CaptureLog.capture z=CaptureLog.capture t).
    { pose proof (CaptureLog.memory z) as Y. rewrite W,CaptureLog.memory in Y;congruence. }
    unfold CaptureLog.capture,CaptureLog.count,CaptureLog.word.
    unfold BootMemory.low,BootMemory.journal in *.
    unfold CaptureLog.fields,CaptureLog.records.
    rewrite K,(same_data _ _ _ _ _ _ V) by lia.
    rewrite (gather_same _ _ _ _ _ _ V) by (cbn;lia).
    rewrite (copied _ _ _ _ 1168 5 V) by (cbn;lia).
    rewrite (copied _ _ _ _ 2098352 _ V) by (right;lia). reflexivity.
  Qed.
  Definition audit pre xs rest k:=
    let input:=pre++xs++rest in
    match BootSeed.test input 0 [] (N.to_nat k) with
    | None=>false
    | Some z=>(BootReplay.count (Closed.clocks z) 0=?k) &&
       forallb (allowed (low pre) (high pre xs)) (Closed.log z) &&
       Receipt.check input (CaptureLog.direct z) (Compact.predict [] Receipt.cap input)
    end.
  Definition reproduced input k z:=
    BootSeed.test input 0 [] (N.to_nat k)=Some z /\ N.of_nat (Closed.clocks z)=k.
  Definition certified input k z:=reproduced input k z /\
    Receipt.agrees input (CaptureLog.direct z) (Compact.predict [] Receipt.cap input).
  Lemma audited pre xs rest k:audit pre xs rest k=true ->
    exists z,certified (pre++xs++rest) k z /\
      forallb (allowed (low pre) (high pre xs)) (Closed.log z)=true.
  Proof.
    unfold audit. destruct (BootSeed.test _ _ _ _) as [z|] eqn:Z;[|discriminate].
    rewrite !andb_true_iff,N.eqb_eq,BootReplay.counter,N.add_0_r,Receipt.checked.
    intros [[K L] R]. exists z. exact (conj (conj (conj Z K) R) L).
  Qed.
  Lemma same_run lo hi input other k z:
    agrees lo hi (BootSeed.seed input 0 []) (BootSeed.seed other 0 []) ->
    reproduced input k z -> forallb (allowed lo hi) (Closed.log z)=true ->
    exists t,reproduced other k t /\ Correspondence.same (agrees lo hi) z t.
  Proof.
    intros H [R C] L. unfold BootSeed.test in R. rewrite BatchRun.same in R.
    destruct (Footprint.replay lo hi true BootSource.rom [0] _ _ _ _ _ _ H R L) as [t [W G]].
    exists t. split;[split|assumption].
    - unfold BootSeed.test. rewrite BatchRun.same. exact W.
    - now rewrite <-(proj2 (proj2 (proj2 G))).
  Qed.
  Definition reference input:=Compact.predict [] Receipt.cap input.
  Definition matches input other:=
    forall o,Receipt.agrees input o (reference input) -> Receipt.agrees other o (reference other).
  Theorem switch pre xs ys rest k:
    len xs=len ys -> high pre xs<=BootMemory.journal ->
    matches (pre++xs++rest) (pre++ys++rest) ->
    audit pre xs rest k=true -> exists t,certified (pre++ys++rest) k t.
  Proof.
    intros L H G W. destruct (audited _ _ _ _ W) as [z [[R V] K]].
    destruct (same_run _ _ _ _ _ _ (initial pre xs ys rest 0 [] L) R K) as [t [T U]].
    exists t. split;[assumption|]. apply G.
    rewrite <- (equal (low pre) (high pre xs) z t ltac:(unfold low;lia) H U). exact V.
  Qed.
  Theorem response input k:BootMemory.blob input -> (exists z,certified input k z) ->
    exists z,BootReplay.finished input 0 [] k z /\
      Publication.verdict input 0 [] z=Some (reference input).
  Proof.
    intros H [z [[R C] V]]. exists z. split.
    - split;[|exact C]. unfold BootReplay.launch.
      rewrite (BootSeed.executes input 0 [] _ H (proj1 (BootReplay.small []) eq_refl)). exact R.
    - exact (proj2 (Publication.exact input 0 [] z [] _ eq_refl) (conj eq_refl V)).
  Qed.
  Corollary deliver input k code: BootMemory.blob input ->
    CaptureLog.outcome (Some (reference input))=code -> (exists z,certified input k z) ->
    BootReplay.delivered input 0 [] k code.
  Proof.
    intros X H Q. destruct (response _ _ X Q) as [z [R W]]. exists z. split;[exact R|now rewrite W].
  Qed.
End BootVariation.
