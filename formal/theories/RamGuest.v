(* SPDX-License-Identifier: Apache-2.0 *)
(* A launch replaces only entry and argument slots. The guest keeps
   committed effects, including the current size after memory.grow. *)
From WAFER Require Export SparseGuest RamPort Session.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module RamGuest.
  Local Open Scope N_scope.
  Local Notation s:=empty_store_record.
  Local Notation h:=ClosedSource.E.host_instance.
  Local Notation init:=SparseSegments.after.
  Definition program xs b:=IndexRam.program xs (Session.mutable b []).
  Definition device xs b:=RamPort.device (program xs b).
  Definition prepare xs b:=Session.prepare h (Driver.attach h) id Session.put s xs b [] [] (init (Binary.ast b)) tt.
  Definition reset b (prev:option IndexRam.ram) a:=
    let idx:=Session.index a in let args:=Session.args a in
    match prev with
    | None=>SparseGuest.build b idx args
    | Some old=>
      let entry:=Records.pair (N.of_nat idx) (SparseGuest.count (Binary.ast b)) in
      IndexRam.put (IndexRam.apply_to old (Rows.vector 2 0 (map Linear.raw args) [])) 0 0 entry end.
  Theorem service xs b:
    RamPort.refines IndexRam.models (device xs b) (Session.closed xs b []).
  Proof. apply RamPort.closed. Qed.
  Theorem load xs b es a prev original:
    Mvp.typing (Binary.ast b) [] es -> SparseGuest.initialized (Binary.ast b) ->
    RamPort.both IndexRam.models prev original ->
    IndexRam.models (reset b prev a) (prepare xs b original a).
  Proof.
    intros T I. destruct prev as [old|],original as [j|];cbn [RamPort.both];try contradiction.
    - intro H. unfold reset,prepare,Session.prepare,Session.put,Rearm.rearm. cbn [id].
      assert (G:Snapshot.data (image (Session.machine s xs b [] [] (init (Binary.ast b)) a)) 0 0=
        Records.pair (N.of_nat (Session.index a)) (SparseGuest.count (Binary.ast b))).
      { rewrite <-(SparseGuest.size _ I). unfold Snapshot.data. cbn [image Session.machine
          Deploy.installed Descriptors.load Materialize.load Rows.pack]. reflexivity. }
      rewrite G. apply IndexRam.write.
      rewrite (SparseBank.vector 2 _ 0 j). apply IndexRam.append. exact H.
    - intros _. exact (SparseGuest.exact xs b es _ _ T I).
  Qed.
End RamGuest.
