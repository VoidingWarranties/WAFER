(* SPDX-License-Identifier: Apache-2.0 *)
(* Publication is conditional on a checked receipt evaluated against
   the original snapshot. No write to an external object is committed
   by the loader. Commit all staged effects or none. *)
From WAFER Require Export CaptureLog BootLaunch Behavior.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module Publication.
  Local Open Scope N_scope.
  Module R:=Receipt.
  Module P:=Compact.
  Module U:=Claims.
  Module J:=Journal.
  Module E:=ClosedSource.E.
  Module D:=Declarations.
  Local Opaque BootLaunch.machine BootLaunch.loaded BootSource.rom BootSource.inst BootSource.store.
  Local Notation final:=(Closed.result Snapshot.store).
  Definition verdict xs n ys z := CaptureLog.inspect xs n ys (CaptureLog.capture z).
  Definition completed b xs n ys (z:final) last :=
    let p:=BootLaunch.machine b xs n ys in
    exists st',@Procedures.prepared E.host_function_eqType false p st' /\
      objects p st' (Closed.state z) /\
      forall f,@reduce_trans E.host_function_eqType E.host_instance
        (tt,BootLaunch.loaded b xs ys,f,Initial.begin_at (BootLaunch.arguments xs n ys) O) (tt,st',f,last).
  Definition observed b xs n ys (z:final) :=
    let p:=BootLaunch.machine b xs n ys in
    exists last,completed b xs n ys z last /\
      Runtime.observed p (image p) PhysicalState.empty (Closed.clocks z)
        (Closed.state z) (Closed.status z) BootSource.result last.
  Lemma observation b xs n ys history ps z :
    let p:=BootLaunch.machine b xs n ys in
    Behavior.closed E.host_instance tt p BootSource.result history (BootLaunch.loaded b xs ys)
      (image p) (BootLaunch.arguments xs n ys) O ->
    Closed.conversation (Driver.local_port p) (image p) Peripheral.Idle (history ps) z ->
    observed b xs n ys z.
  Proof.
    intros p K V.
    destruct (Behavior.call_result E.host_instance tt _ _ _ _ _ _ _ _ _ K V)
      as [st [last [Q [H [S T]]]]].
    exists last. split;[exists st;auto|exact S].
  Qed.
  Lemma success b xs n ys z :
    observed b xs n ys z -> Closed.status z=0 ->
    exists i,completed b xs n ys z (Flow.stack [VAL_int32 i]) /\
      Snapshot.get (Closed.state z) 2 0=Some (Linear.raw (VAL_int32 i)).
  Proof.
    intros [last [V [[_ [[[]|] [A [B C]]]]|[[A _]|[A _]]]]] H;
      try discriminate;try lia;try congruence.
    subst last. eexists;split;[exact V|exact (proj1 (proj2 C))].
  Qed.
  Lemma failure b xs n ys z :
    observed b xs n ys z -> Closed.status z=1 -> completed b xs n ys z [AI_trap].
  Proof. intros [last [V [[A _]|[[A ->]|[A _]]]]] H;auto;congruence. Qed.
  Theorem exact xs n ys z e p :
    CatalogBytes.decode n ys=Some e ->
    (verdict xs n ys z=Some p <->
      P.predict e R.cap xs=p /\ R.agrees xs (CaptureLog.direct z) p).
  Proof.
    intro H. unfold verdict. rewrite CaptureLog.exact,<-R.certifies. split.
    - intros [e' [U0 V]]. congruence.
    - intro V;now exists e.
  Qed.
  Section Store.
    Context {hf:eqtype.Equality.type} (h:host hf) (x:eqtype.Equality.sort (host_state h)).
    Variable s:store_record (eqtype.Equality.sort hf).
    Variable d:Catalog.directory.
    Variable e:U.env.
    Variable xs:list N.
    Variable n:N.
    Variable ys:list N.
    Hypothesis wire:CatalogBytes.decode n ys=Some e.
    Hypothesis sync:U.synced s d e.
    Definition commit z :=
      if CaptureLog.outcome (verdict xs n ys z)=?1
      then Install.commit s (Install.run s d R.cap xs)
      else s.
    Theorem agreement z p : verdict xs n ys z=Some p <->
      P.exact s d e R.cap xs p /\ R.agrees xs (CaptureLog.direct z) p.
    Proof. pose proof (P.decides _ _ _ sync R.cap xs p) as H.
      rewrite (exact xs n ys z e p wire),H. reflexivity. Qed.
    Theorem rollback z : CaptureLog.outcome (verdict xs n ys z)<>1 -> commit z=s.
    Proof.
      unfold commit. intros K. destruct (N.eqb_spec (CaptureLog.outcome (verdict xs n ys z)) 1);[contradiction|reflexivity].
    Qed.
    Theorem rejected b z r :
      observed b xs n ys z -> verdict xs n ys z=Some (P.Rejected r) ->
      completed b xs n ys z [AI_trap] /\ Install.rejected h s d R.cap xs r /\
      CaptureLog.word (Closed.state z) CaptureLog.fields=R.code r /\ commit z=s.
    Proof.
      intros O H.
      destruct (proj1 (agreement _ _) H) as [T [A [B C]]].
      split;[exact (failure _ _ _ _ _ O A)|].
      cbn [P.exact] in T. apply (Install.exact h x) in T.
      split;[exact T|]. split; [exact B|apply rollback;rewrite H;destruct r;discriminate].
    Qed.
    Definition issued b z is es us vs :=
      let m:=Binary.ast b in
      Forall2 (U.refers s d e) vs us /\
      Install.run s d R.cap xs=Install.Success b is es vs (Instantiate.built s m vs) /\
      Install.accepted h s d R.cap xs b is es vs (Instantiate.built s m vs) /\
      commit z=Instantiate.after s m vs.
    Theorem prepared boot z b is es us :
      observed boot xs n ys z -> verdict xs n ys z=Some (P.Prepared b is es us) ->
      let rs:=J.rows b us in let m:=Closed.state z in
      (exists i,completed boot xs n ys z (Flow.stack [VAL_int32 i]) /\
         Linear.raw (VAL_int32 i)=D.len rs) /\
      CaptureLog.count m=D.len rs /\
      (forall j w,nth_error (J.stream rs) j=Some w ->
        CaptureLog.records+4*N.of_nat j+4<=CaptureLog.records+24*R.events /\ CaptureLog.word m (CaptureLog.records+4*N.of_nat j)=w) /\
      (exists vs,issued b z is es us vs).
    Proof.
      intros O H rs m. destruct (proj1 (agreement _ _) H) as [[vs [F [_ T]]] A].
      destruct (CaptureLog.all_records _ _ _ _ _ _ A) as [Y [C W]].
      destruct (success _ _ _ _ _ O Y) as [i [Done K]]. split.
      - exists i. split; [exact Done|]. transitivity (CaptureLog.count (Closed.state z)); [|exact C].
        destruct A as [_ [_ [_ [Q _]]]]. change (Snapshot.data (Closed.state z) 2 0=
           CaptureLog.count (Closed.state z)) in Q. unfold Snapshot.data in Q. now rewrite K in Q.
      - split;[exact C|]. split;[exact W|]. exists vs.
        split; [exact F|]. split;[exact T|]. split.
        + apply (Install.exact h x) in T. exact T.
        + unfold commit. rewrite H,T. reflexivity.
    Qed.
  End Store.
End Publication.
