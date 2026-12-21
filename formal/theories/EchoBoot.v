(* SPDX-License-Identifier: Apache-2.0 *)
(* The only source of a hosted image is an exact frozen report.
   Distinguish corruption, semantic rejection and capacity refusal. *)
From WAFER Require Export HostModule BootSeed RamRead.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module EchoBoot.
  Local Open Scope N_scope.
  Local Opaque BootSource.rom BootSeed.file BootLaunch.loaded.
  Import HostModule.
  Inductive disposition:=Fault | Reject (why:Install.reason) | Full | Admit (g:guest).
  Definition decide xs e o:=
    match Receipt.certify e xs o with
    | None=>Fault
    | Some (Compact.Rejected why)=>Reject why
    | Some (Compact.Prepared b is es _)=>
      match install xs e b is es with None=>Full|Some g=>Admit g end
    end.
  Definition finish xs n ys m c:=
    match CatalogBytes.decode n ys with
    | Some e=>decide xs e (RamRead.report m c)
    | None=>Fault end.
  Definition granted xs n ys m c g:=
    ready g /\ code g=xs /\ CatalogBytes.decode n ys=Some (env g) /\
    exists us,RamRead.decision xs n ys m c=Some (Compact.Prepared (file g) (imports g) (exports g) us) /\
      HostLink.checked (env g) xs (file g) (imports g) (exports g) us /\
      install xs (env g) (file g) (imports g) (exports g)=Some g.
  Theorem grant xs n ys m c g:finish xs n ys m c=Admit g -> granted xs n ys m c g.
  Proof.
    unfold finish. destruct (CatalogBytes.decode n ys) as [e|] eqn:D;[|discriminate].
    unfold decide. destruct (Receipt.certify _ _ _) as [[r|b is es us]|] eqn:C;try discriminate.
    destruct (install _ _ _ _ _) as [v|] eqn:I;[|discriminate]. intro H. injection H as ->.
    pose proof (proj1 (proj1 (Receipt.certifies _ _ _ _) C)) as P.
    destruct (admitted _ _ _ _ _ _ _ P I) as [K [X [Y [T [V E]]]]].
    unfold granted. rewrite X,Y,T,V,E. split;[exact K|]. split;[reflexivity|]. split;[exact D|].
    exists us. split;[unfold RamRead.decision;now rewrite D|now split].
  Qed.
  Theorem corrupt xs n ys m c:finish xs n ys m c=Fault <-> RamRead.decision xs n ys m c=None.
  Proof.
    unfold finish,RamRead.decision,decide. destruct (CatalogBytes.decode _ _) as [e|];[|now split].
    destruct (Receipt.certify _ _ _) as [[r|b is es us]|];try solve [split;congruence].
    destruct (install _ _ _ _ _);split;congruence.
  Qed.
  Theorem reject xs n ys m c r:finish xs n ys m c=Reject r ->
    RamRead.decision xs n ys m c=Some (Compact.Rejected r) /\
    exists e,CatalogBytes.decode n ys=Some e /\
      Install.rejected EchoHost.service (HostCatalog.store e) (HostCatalog.directory e)
        Receipt.cap xs r.
  Proof.
    unfold finish,RamRead.decision. destruct (CatalogBytes.decode _ _) as [e|] eqn:D;[|discriminate].
    unfold decide. destruct (Receipt.certify _ _ _) as [[w|b is es us]|] eqn:C;try discriminate.
    - intro E. injection E as ->. split;[reflexivity|]. exists e. split;[reflexivity|].
      exact (proj1 (proj1 (Receipt.rejected EchoHost.service [] _ _ _
        (HostCatalog.agreement e) _ _ _) C)).
    - destruct (install _ _ _ _ _);discriminate.
  Qed.
  Theorem full xs n ys m c:finish xs n ys m c=Full ->
    exists e b is es us vs,CatalogBytes.decode n ys=Some e /\
      RamRead.decision xs n ys m c=Some (Compact.Prepared b is es us) /\
      HostLink.installed e xs b is es vs /\
      HostFit.room (HostCatalog.contents e) xs b is vs=false.
  Proof.
    unfold finish. destruct (CatalogBytes.decode _ _) as [e|] eqn:D;[|discriminate].
    unfold decide. destruct (Receipt.certify _ _ _) as [[w|b is es us]|] eqn:C;try discriminate.
    destruct (install _ _ _ _ _) eqn:I;[discriminate|]. intros _.
    destruct (proj1 (space _ _ _ _ _ _ (proj1 (proj1 (Receipt.certifies _ _ _ _) C))) I)
      as [vs [K R]].
    exists e,b,is,es,us,vs. unfold RamRead.decision. rewrite D,C. now repeat first [assumption|split].
  Qed.
  Theorem private xs n ys t:BootMemory.blob xs -> BootMemory.blob ys ->
    Protection.frame (BootSeed.seed xs n ys) t ->
    (forall a,Snapshot.global_key t a=a) /\
    forall a,a<>0 -> Snapshot.get t 5 a=Snapshot.get (BootSeed.seed xs n ys) 5 a.
  Proof.
    intros X Y H.
    assert (D:forall a,Snapshot.global_key (BootSeed.seed xs n ys) a=a).
    { intro a. rewrite <-(BootSeed.exact _ _ _ X Y). apply Rows.unaliased.
      apply Rows.direct. }
    split;[intro a;rewrite (Protection.mapping _ _ H);apply D|].
    exact (Protection.other_globals _ _ H (D 0)).
  Qed.
End EchoBoot.
