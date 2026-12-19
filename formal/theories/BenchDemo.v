(* SPDX-License-Identifier: Apache-2.0 *)
(* Specialization to a closed instance. Program metadata and the store
   for the first invocation are determined by the original bytes. *)
From Sable Require Export BenchCalls.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Import Bench.
Module BenchDemo.
  Local Open Scope N_scope.
  Local Notation h:=ClosedSource.E.host_instance.
  Local Notation s:=empty_store_record.
  Local Notation pack:=(Driver.attach h).
  Definition decode xs:=match Compact.predict [] Receipt.cap xs with
    | Compact.Prepared b _ es _=>(b,es)
    | _=>(Binary.File [] [] [] [] [] [] [] None [] [] [],[]) end.
  Definition file xs:=fst (decode xs).
  Definition exports xs:=snd (decode xs).
  Definition init xs:=Instantiate.after s (Binary.ast (file xs)) [].
  Definition io xs:=Session.closed xs (file xs) [].
  Definition usable xs:=
    BootReplay.bounded xs=true /\ ClosedSource.fits xs (file xs)=true /\
    Compact.predict [] Receipt.cap xs=Compact.Prepared (file xs) [] (exports xs) [].
  Definition prepare xs:=Session.prepare h pack id Session.put s xs (file xs) [] [] (init xs) tt.
  Definition attempt xs prev a:=
    BatchRun.run (Protection.limited false (io xs)) 512
      (prepare xs prev a) Peripheral.Idle PhysicalState.empty.
  Definition response xs prev a:=
    match attempt xs prev a with Some z=>z|None=>Closed.finish [] 255 end.
  Definition physical xs:=BenchCalls.performs h pack id Session.put (io xs) s xs (file xs) [] [] (init xs) tt.
  Definition sequence xs:=BenchCalls.sequence h pack id Session.put (io xs)
    s xs (file xs) [] (exports xs) [] (init xs) tt.
  Lemma recompute xs prev a z:
    BatchRun.run (Protection.limited false (io xs)) (Closed.clocks z)
      (prepare xs prev a) Peripheral.Idle PhysicalState.empty=Some z -> physical xs prev a z.
  Proof. rewrite BatchRun.same. exact (fun p=>p). Qed.
  Definition wires xs:=BenchCalls.wired h pack id Session.put (io xs) s xs (file xs) [] [] (init xs) tt.
  Definition meaning xs:=Session.meaning h pack id Session.put (io xs) s xs (file xs)
    [] [] (init xs) false tt None tt (init xs).
  Definition complete xs k ts starts release:=
    forall a ds delay,served (N.to_nat k) ds -> BenchCalls.fair delay ->
    exists z v last,BenchBoot.local xs k (file xs) (exports xs) a ds z v /\
      wires xs delay O None (approved v (file xs)) ts last /\ meaning xs ts /\
      Handoff.count Handoff.starts Handoff.Idle (Session.schedule (file xs) ts)=starts /\
      published last release.
  Theorem end_to_end xs k ts:usable xs -> BootReplay.delivered xs 0 [] k 1 ->
    sequence xs true None ts ->
    complete xs k ts (match Binary.start (file xs) with Some _=>1%nat|None=>O end)
      (Session.released (file xs) ts).
  Proof.
    intros [X [F W]] D S0 a ds delay Q T.
    destruct (BenchBoot.accepted _ _ _ _ (proj1 (BootReplay.small _) X) D W a ds Q)
      as [z [v B]].
    pose proof B as [_ [_ [[_ [_ [[[ _ [J _]] _] _]]] _]]].
    pose proof (ClosedSource.within empty_store_record _ _ J F) as K.
    destruct (BenchCalls.continue h tt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B K
      (Session.local h s xs (file xs) [] [] (init xs)) ts S0 delay T) as [last E].
    exists z,v,last. split;assumption.
  Qed.
End BenchDemo.
