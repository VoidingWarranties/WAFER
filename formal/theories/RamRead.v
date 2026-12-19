(* SPDX-License-Identifier: Apache-2.0 *)
(* Access only the frozen result slot and the bounded journal. Never
   reconstruct a list of historical writes from the executable RAM. *)
From Sable Require Export RamPort CaptureLog.
From Coq Require Import NArith Bool List Lia.
Import ListNotations IndexRam.
Module RamRead.
  Local Open Scope N_scope.
  Definition word m i:=RamPort.gather m i 4.
  Fixpoint words m a (n:nat):=
    match n with O=>[] | S k=>word m a::words m (a+4) k end.
  Definition report m c:=
    let f:=CaptureLog.fields in let n:=word m (f+8) in
    Receipt.Report c (data m 2 0) (word m f) (word m (f+4)) n (word m (f+12)) (word m (f+16))
      (words m CaptureLog.records (CaptureLog.take c n)).
  Definition decision xs n ys m c:=
    match CatalogBytes.decode n ys with
    | None=>None
    | Some e=>Receipt.certify e xs (report m c) end.
  Lemma sequence m s a n:models m s -> words m a n=CaptureLog.words s a n.
  Proof.
    intros H. revert a. induction n as [|n IH];intro a;[reflexivity|].
    cbn [words CaptureLog.words]. rewrite IH. unfold word,CaptureLog.word.
    now rewrite (RamPort.read_bytes _ _ H).
  Qed.
  Theorem captured m z:models m (Closed.state z) ->
    report m (Closed.status z)=CaptureLog.direct z.
  Proof.
    intro H. unfold report,CaptureLog.direct,CaptureLog.count,word,CaptureLog.word.
    rewrite (byte _ _ _ _ H),!(RamPort.read_bytes _ _ H). now rewrite (sequence _ _ _ _ H).
  Qed.
  Theorem verdict xs n ys m z:models m (Closed.state z) ->
    decision xs n ys m (Closed.status z)=CaptureLog.inspect xs n ys (CaptureLog.capture z).
  Proof.
    intro H. unfold decision,CaptureLog.inspect,CaptureLog.validate.
    now rewrite CaptureLog.memory,(captured _ _ H).
  Qed.
  Theorem bounded m c:Declarations.len (Receipt.journal (report m c))<=6*Receipt.events.
  Proof.
    assert (L:forall a n,length (words m a n)=n).
    { intros a n. revert a. induction n as [|n IH];intro a;[reflexivity|].
      cbn [length words]. now rewrite IH. }
    unfold Declarations.len,report. cbn [Receipt.journal]. rewrite L.
    unfold CaptureLog.take. destruct (_ && _) eqn:D;[|lia]. apply andb_true_iff in D as [_ B].
    apply N.leb_le in B. lia.
  Qed.
End RamRead.
