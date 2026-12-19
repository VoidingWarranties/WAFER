(* SPDX-License-Identifier: Apache-2.0 *)
(* Frozen return slot, 20 byte report and a bounded read of the staging
   region. The wire checker and a direct read of memory agree exactly. *)
From Sable Require Export Receipt.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
Module CaptureLog.
  Local Open Scope N_scope.
  Module R:=Receipt.
  Module J:=Journal.
  Module P:=Compact.
  Module D:=Declarations.
  Definition fields:=1168.
  Definition records:=2098352.
  Fixpoint decode bs :=
    match bs with
    | []=>Some []
    | a::b::c::d::bs=>
      match decode bs with
      | Some vs=>Some (Transactions.unpack [a;b;c;d]::vs)
      | None=>None end
    | _=>None end.
  Record packet := Packet {halt:N; result:N; info:list N; log:list N}.
  Definition read o :=
    match decode (info o),decode (log o) with
    | Some [t;x;n;i;y],Some vs=>Some (R.Report (halt o) (result o) t x n i y vs)
    | _,_=>None end.
  Definition validate e xs o :=
    match read o with Some r=>R.certify e xs r|None=>None end.
  Definition inspect xs n ys o :=
    match CatalogBytes.decode n ys with
    | Some e=>validate e xs o
    | None=>None end.
  Definition word m a:=Snapshot.gather m a 4.
  Fixpoint copied m a (n:nat) :=
    match n with
    | O=>[]
    | S k=>Snapshot.data m 4 a::Snapshot.data m 4 (a+1)::
           Snapshot.data m 4 (a+2)::Snapshot.data m 4 (a+3)::copied m (a+4) k end.
  Fixpoint words m a (n:nat) :=
    match n with
    | O=>[]
    | S k=>word m a::words m (a+4) k end.
  Lemma unpack m a n : decode (copied m a n)=Some (words m a n).
  Proof.
    revert a. induction n as [|n IH];intros a;[reflexivity|].
    cbn [copied decode words]. rewrite IH.
    unfold word. cbn [Snapshot.gather Transactions.unpack].
    replace (a+1+1+1) with (a+3) by lia. replace (a+1+1) with (a+2) by lia.
    reflexivity.
  Qed.
  Lemma size m a n : D.len (copied m a n)=4*N.of_nat n.
  Proof.
    unfold D.len. revert a. induction n as [|n IH];intro a;[reflexivity|].
    specialize (IH (a+4)). cbn [copied length]. lia.
  Qed.
  Definition count m:=word m (fields+8).
  Definition take halt n:=if (halt=?0) && (n<=?R.events) then (6*N.to_nat n)%nat else O.
  Definition capture (z:Closed.result Snapshot.store) :=
    let m:=Closed.state z in let c:=Closed.status z in
    Packet c (Snapshot.data m 2 0) (copied m fields 5) (copied m records (take c (count m))).
  Definition direct (z:Closed.result Snapshot.store) :=
    let m:=Closed.state z in let c:=Closed.status z in
    R.Report c (Snapshot.data m 2 0)
      (word m fields) (word m (fields+4)) (count m) (word m (fields+12)) (word m (fields+16))
      (words m records (take c (count m))).
  Theorem memory z : read (capture z)=Some (direct z).
  Proof.
    unfold read,capture. cbn [info log result halt]. rewrite !unpack. reflexivity.
  Qed.
  Theorem bounded z : D.len (info (capture z))=20 /\ D.len (log (capture z))<=24*R.events.
  Proof.
    unfold capture. cbn [log info]. rewrite !size. split;[reflexivity|].
    unfold take. destruct (N.eqb _ _ && _ ) eqn:E; [|lia].
    apply andb_true_iff in E as [_ B]. apply N.leb_le in B. lia.
  Qed.
  Theorem exact xs n ys z p :
    inspect xs n ys (capture z)=Some p <->
    exists e,CatalogBytes.decode n ys=Some e /\ R.certify e xs (direct z)=Some p.
  Proof.
    unfold inspect,validate. rewrite memory. destruct (CatalogBytes.decode n ys) as [e|].
    - split;[intro E;now exists e|intros [u [E K]];congruence].
    - split;[discriminate|intros [u [E K]];discriminate].
  Qed.
  Lemma at_word m a n j w : nth_error (words m a n) j=Some w ->
    word m (a+4*N.of_nat j)=w.
  Proof.
    revert a j. induction n as [|n IH];intros a [|j] E;try discriminate.
    - rewrite N.add_0_r. now inversion E.
    - replace (a+4*N.of_nat (S j)) with (a+4+4*N.of_nat j) by lia.
      apply IH. exact E.
  Qed.
  Lemma all_records z xs b is es us :
    R.agrees xs (direct z) (P.Prepared b is es us) ->
    let m:=Closed.state z in let rs:=J.rows b us in
    Closed.status z=0 /\ count m=D.len rs /\
    forall j w,nth_error (J.stream rs) j=Some w ->
      records+4*N.of_nat j+4<=records+24*R.events /\
      word m (records+4*N.of_nat j)=w.
  Proof.
    intros [H [_ [_ [_ [C [B [_ [_ L]]]]]]]] m rs. split;[exact H|]. split;[exact C|].
    intros j w E. split.
    - assert (Y:N.of_nat j<D.len (J.stream (J.rows b us))).
      { assert ((j<length (J.stream rs))%nat) by (apply nth_error_Some;congruence).
        unfold D.len,rs in *. lia. }
      rewrite J.size in Y. lia.
    - unfold rs in E. rewrite <-L in E. eapply at_word. exact E.
  Qed.
  Definition outcome v :=
    match v with
    | Some (P.Prepared _ _ _ _)=>1
    | Some (P.Rejected r)=>1+R.code r
    | None=>0 end.
  Definition judge xs n ys h v raw staged :=
    outcome (inspect xs n ys (Packet h v raw staged)).
  Lemma ready xs n ys o :
    outcome (inspect xs n ys o)=1 <->
      exists b is es us,inspect xs n ys o=Some (P.Prepared b is es us).
  Proof.
    destruct (inspect _ _ _ _) as [[r|b is es us]|].
    - split;[destruct r;discriminate|intros [? [? [? [? H]]]];discriminate].
    - split;[intro; eauto 6|reflexivity].
    - split;[discriminate|intros [? [? [? [? H]]]];discriminate].
  Qed.
End CaptureLog.
