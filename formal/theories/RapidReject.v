(* SPDX-License-Identifier: Apache-2.0 *)
(* A rejected candidate can contain an out-of-range 32-bit index.
   The WasmCert AST uses unary naturals for these fields. Reducing the
   short-circuit validity check lazily avoids constructing the whole
   index in the VM. The machine run is still checked by reflection. *)
From WAFER Require Export RapidBoot.
From Coq Require Import List NArith Bool.
Import ListNotations.
Module RapidReject.
  Local Open Scope N_scope.
  Local Opaque Rapid.run Receipt.check Compact.predict.
  Definition decision r xs k :=
    match Rapid.run (Protection.limited true BootRam.device) k (BootRam.start xs 0 []) with
    | None=>false
    | Some (m,s,t)=>(t=?k) && Receipt.check xs (RamRead.report m s) (Compact.Rejected r)
    end.
  Lemma code r:0<1+Receipt.code r.
  Proof. destruct r;reflexivity. Qed.
  Theorem confirm xs k r:
    Compact.predict [] Receipt.cap xs=Compact.Rejected r ->
    BootReplay.bounded xs && decision r xs k=true ->
    RapidBoot.verified (RapidBoot.Input xs 0 [] k (1+Receipt.code r)).
  Proof.
    intros P E. apply andb_true_iff in E as [B D]. unfold decision in D.
    apply RapidBoot.certify. unfold RapidBoot.check,RapidBoot.run.
    cbn [RapidBoot.count RapidBoot.bytes RapidBoot.catalog RapidBoot.clocks RapidBoot.result].
    destruct (Rapid.run _ _ _) as [[[m s] t]|] eqn:H;[|discriminate].
    apply andb_true_iff in D as [T V]. unfold RamRead.decision.
    change (CatalogBytes.decode 0 []) with (@Some Claims.env []).
    cbv iota beta zeta. unfold Receipt.certify. rewrite P,V.
    change ((BootReplay.bounded xs && true && true) &&
      ((0<?1+Receipt.code r) && (t=?k) && (1+Receipt.code r=?1+Receipt.code r))=true).
    now rewrite B,T,N.eqb_refl,(proj2 (N.ltb_lt _ _) (code r)).
  Qed.
End RapidReject.
