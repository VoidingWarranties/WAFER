(* SPDX-License-Identifier: Apache-2.0 *)
(* A certificate is an exact input tuple and a proposed clock count and
   result code. Recheck by reducing the certified schedule, including the
   actual bootstrap process and the independent receipt. *)
From WAFER Require Export Rapid BurstBoot.
From Coq Require Import List NArith Bool Lia.
Import ListNotations.
Module RapidBoot.
  Local Open Scope N_scope.
  Definition run xs n ys fuel:=
    match Rapid.run (Protection.limited true BootRam.device) fuel (BootRam.start xs n ys) with
    | None=>None
    | Some (m,c,k)=>Some (k,CaptureLog.outcome (RamRead.decision xs n ys m c)) end.
  Lemma delivers xs n ys fuel k code:
    BootMemory.blob xs -> n<2^32 -> BootMemory.blob ys ->
    run xs n ys fuel=Some (k,code) -> BootReplay.delivered xs n ys k code.
  Proof.
    intros X N Y H. apply (BurstBoot.delivers _ _ _ fuel _ _ X N Y).
    unfold run in H. unfold BurstBoot.run. destruct (Rapid.run _ _ _) eqn:E;[rewrite (Rapid.refine _ _ _ _ E);exact H|discriminate].
  Qed.
  Record example:=Input {bytes:list N; count:N; catalog:list N; clocks:N; result:N}.
  Definition check e:=
    BootReplay.bounded (bytes e) && (count e<?2^32) && BootReplay.bounded (catalog e) &&
    match run (bytes e) (count e) (catalog e) (clocks e) with
    | Some (k,c)=>(0<?c) && (k=?clocks e) && (c=?result e)
    | _=>false end.
  Definition verified e:=
    BootMemory.blob (bytes e) /\ count e<2^32 /\ BootMemory.blob (catalog e) /\
    0<result e /\
    BootReplay.delivered (bytes e) (count e) (catalog e) (clocks e) (result e).
  Theorem certify e:check e=true -> verified e.
  Proof.
    unfold check. rewrite !andb_true_iff. intros [[[X N] Y] H].
    apply BootReplay.small in X,Y. apply N.ltb_lt in N.
    destruct (run _ _ _ _) as [[k c]|] eqn:E;[|discriminate].
    rewrite !andb_true_iff,N.ltb_lt,!N.eqb_eq in H.
    destruct H as [[K ->] ->]. exact (conj X (conj N (conj Y (conj K (delivers _ _ _ _ _ _ X N Y E))))).
  Qed.
  Theorem verify es:forallb check es=true -> Forall verified es.
  Proof.
    rewrite forallb_forall,Forall_forall. intros H e A. exact (certify e (H e A)).
  Qed.
End RapidBoot.
