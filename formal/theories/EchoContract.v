(* SPDX-License-Identifier: Apache-2.0 *)
(* An actual successful mailbox write implements a WasmCert host
   application. The bounds monitor cannot alter this service. *)
From Sable Require Export EchoTyped BoundedPort CatalogBytes.
From Coq Require Import FunctionalExtensionality.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module EchoContract.
  Local Open Scope N_scope.
  Theorem invert v:CatalogBytes.scalar (typeof v) (Linear.raw v)=v.
  Proof.
    destruct v as [i|i|f|f];unfold Linear.raw;cbn [typeof CatalogBytes.scalar Linear.unsigned].
    - rewrite Z2N.id by apply Wasm_int.Int32.unsigned_range. now rewrite Wasm_int.Int32.repr_unsigned.
    - rewrite Z2N.id by apply Wasm_int.Int64.unsigned_range. now rewrite Wasm_int.Int64.repr_unsigned.
    - rewrite Z2N.id by apply Int.unsigned_range. now rewrite Int.repr_unsigned,Float32.of_to_bits.
    - rewrite Z2N.id by apply Int64.unsigned_range. now rewrite Int64.repr_unsigned,Float.of_to_bits.
  Qed.
  Definition handle p:=EchoRam.handler CatalogBytes.scalar (EchoTyped.types p).
  Definition failed:External.reports EchoRam.log:=fun _ _ _ _ _=>false.
  Theorem contract p:External.contract EchoHost.service p (handle p) failed.
  Proof.
    intros x m s idx fp vs addr r fn P O A F I.
    destruct (handle p x m idx fp (fp+History.len vs)) as [[[y t] v]|] eqn:R;
      [|discriminate].
    destruct (EchoTyped.delivered _ _ invert _ _ _ _ _ _ _ _ _ _ _ _ P A F I R)
      as [B [-> [-> ->]]].
    destruct (proj1 (BoundedPort.accepts m) B) as [n [top K]].
    exists s,(EchoReply.result vs r),n,top. split;[exact P|]. split;[exact O|].
    split;[intros j a H;reflexivity|]. split;[exact K|]. split;[reflexivity|].
    split;[exact (proj1 (proj2 (EchoReply.returned _ _)))|].
    destruct fn. apply EchoReply.applies.
  Qed.
  Lemma identity p:BoundedPort.monitor (handle p)=handle p.
  Proof.
    extensionality x. extensionality m. extensionality i. extensionality a. extensionality b.
    unfold BoundedPort.monitor. destruct (handle p x m i a b) as [[[y t] v]|] eqn:J;[|reflexivity].
    pose proof (proj1 (EchoReply.selection _ _ _ _ _ _ _ _ _ _ J)) as H.
    change (BoundedPort.valid t=true) in H. now rewrite H.
  Qed.
End EchoContract.
