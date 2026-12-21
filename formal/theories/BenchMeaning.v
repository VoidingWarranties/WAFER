(* SPDX-License-Identifier: Apache-2.0 *)
(* Decode each successful result directly from its returned slot.
   Compose an arbitrary sequence of closed calls, retaining the
   WasmCert store from one reduction as input to the next. *)
From WAFER Require Export BenchDemo.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module BenchMeaning.
  Local Open Scope N_scope.
  Definition returned r m:=
    match r with
    | None=>[]
    | Some t=>[CatalogBytes.scalar t (Snapshot.data m 2 0)] end.
  Theorem invert v:CatalogBytes.scalar (typeof v) (Linear.raw v)=v.
  Proof.
    destruct v as [i|i|f|f];unfold Linear.raw;cbn [typeof CatalogBytes.scalar Linear.unsigned].
    - rewrite Z2N.id by apply Wasm_int.Int32.unsigned_range. now rewrite Wasm_int.Int32.repr_unsigned.
    - rewrite Z2N.id by apply Wasm_int.Int64.unsigned_range. now rewrite Wasm_int.Int64.repr_unsigned.
    - rewrite Z2N.id by apply Int.unsigned_range. now rewrite Int.repr_unsigned,Float32.of_to_bits.
    - rewrite Z2N.id by apply Int64.unsigned_range. now rewrite Int64.repr_unsigned,Float.of_to_bits.
  Qed.
  Lemma observed {M} (io:Peripheral.port M) imports r m n log t last:
    Journey.meaning io imports r m PhysicalState.empty n log t 0 last ->
    last=Flow.stack (returned r t).
  Proof.
    intros [[_ [[v|] [H [L G]]]]|[[K _]|[[K _]|[K _]]]];try lia;
      destruct r as [r|];try discriminate;try exact L.
    change ([typeof v]=[r]) in H. injection H as <-.
    assert (S:Snapshot.get t 2 0=Some (Linear.raw v)) by exact (proj1 (proj2 G)).
    cbn [returned]. unfold Snapshot.data. now rewrite S,invert.
  Qed.
  Local Notation h:=ClosedSource.E.host_instance.
  Local Notation E:=ClosedSource.E.host_function_eqType.
  Local Notation store:=ClosedSource.E.store_record.
  Local Notation seed:=empty_store_record.
  Local Notation turn:=(Session.request*Closed.result Snapshot.store)%type.
  Definition exit (a:Session.request) (z:Closed.result Snapshot.store):=
    if Closed.status z=?0 then Flow.stack (returned (Session.result a) (Closed.state z))
    else [AI_trap].
  Definition outcomes (ts:list turn):=forallb (fun t=>Closed.status (snd t)<=?7) ts.
  Definition run b s a z u:=
    Session.selected seed b [] a /\
    forall f,@reduce_trans E h
      (tt,s,f,Initial.begin_at (Session.args a) (Session.address seed b [] a)) (tt,u,f,exit a z).
  Inductive steps (b:Binary.file):store->list turn->store->Prop:=
    | end_calls s:steps b s [] s
    | more s a z u tail t:run b s a z u -> steps b u tail t -> steps b s ((a,z)::tail) t.
  Section History.
    Variable xs:list N.
    Local Notation b:=(BenchDemo.file xs).
    Local Notation u:=(BenchDemo.init xs).
    Local Notation meaning:=(Session.meaning h (Driver.attach h) id Session.put (BenchDemo.io xs)
      seed xs b [] [] u false tt).
    Lemma calls prev x s ts:meaning prev x s ts -> outcomes ts=true -> exists t,steps b s ts t.
    Proof.
      intro Q. induction Q as [prev x s|prev x s a m z D K H|prev x s a m z y s' out last tail D K H V T IH].
      - intro. exists s. constructor.
      - cbn [outcomes forallb snd]. rewrite H. discriminate.
      - unfold outcomes in *. cbn [forallb snd]. rewrite andb_true_iff,N.leb_le. intros [B P].
        destruct (IH P) as [t R]. exists t. apply (more b s a z s' tail t);[|exact R].
        split;[exact (proj2 K)|].
        destruct V as [A [_ [_ [_ [Y [_ Z]]]]]]. destruct x,y. intro f. specialize (Z f).
        change (Closed.state z=out) in A. unfold exit. rewrite A.
        destruct (N.eqb_spec (Closed.status z) 0) as [J|J].
        + rewrite J in Y. rewrite <- (observed _ _ _ _ _ _ _ _ Y). exact Z.
        + rewrite (Invocation.trapped _ _ _ _ _ _ _ (Closed.status z) _ ltac:(lia) Y) in Z. exact Z.
    Qed.
  End History.
  Definition verified xs k ts starts release:=
    forall a ds delay,Bench.served (N.to_nat k) ds -> BenchCalls.fair delay ->
    exists z v last t,
      BenchBoot.local xs k (BenchDemo.file xs) (BenchDemo.exports xs) a ds z v /\
      BenchDemo.wires xs delay O None (Bench.approved v (BenchDemo.file xs)) ts last /\
      steps (BenchDemo.file xs) (Publication.commit seed [] xs 0 [] z) ts t /\
      Handoff.count Handoff.starts Handoff.Idle (Session.schedule (BenchDemo.file xs) ts)=starts /\
      Bench.published last release.
  Theorem reductions xs k ts starts release:
    BenchDemo.complete xs k ts starts release -> outcomes ts=true -> verified xs k ts starts release.
  Proof.
    intros V X a ds delay Q H. destruct (V a ds delay Q H) as [z [v [last [B [W [M [S0 P]]]]]]].
    destruct (calls xs _ _ _ _ M X) as [t R]. exists z,v,last,t.
    split;[exact B|]. split;[exact W|]. split;[|now split].
    pose proof B as [_ [_ [[_ [_ [_ K]]] _]]]. now rewrite K.
  Qed.
  Definition result (turn0:turn):=exit (fst turn0) (snd turn0).
  Lemma head b s a z ts t: steps b s ((a,z)::ts) t -> exists u,run b s a z u /\ steps b u ts t.
  Proof. inversion 1;subst;eauto. Qed.
End BenchMeaning.
