(* SPDX-License-Identifier: Apache-2.0 *)
(* Join the two independent executions. A successful pin conversation
   suffices to recover the exact output, regardless of its clock budget.
   All delays are allowed in the forward direction as well. *)
From WAFER Require Export TreePath TreeLoop TreeImage SiliconExecution.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module TreeDelivery.
  Local Open Scope N_scope.
  Local Opaque TreeBoot.program Request.prepare TreeImage.firmware
    TreeBus.model Closed.run Closed.drive PowerModel.circuit Sequential.tick.
  Local Notation engine:=TreeBus.model.
  Local Notation idle:=Peripheral.Idle.
  Local Notation net:=PowerModel.circuit.
  Local Notation g:=TreeWasm.guest.
  Definition start xs n ys:=TreePath.begin_run (TreeImage.initial xs n ys).
  Definition outcome z ws:=
    Closed.status z=0 /\ TreeBus.x0 (fst (Closed.state z))=0 /\
    snd (Closed.state z)=TreeImage.final ws.
  Definition cycles a:=N.to_nat (TreePath.clocks a).
  Definition delivers xs n ys ws:=
    exists k z,
      Closed.run engine k (start xs n ys) idle PhysicalState.empty=Some z /\ outcome z ws.
  Definition pins xs n ys ps z:=Closed.conversation engine (start xs n ys) idle ps z.
  Theorem complete xs n ys:
    let s:=TreeImage.initial xs n ys in
    let ws:=Request.prepare (xs,n,ys) in
    let t:=TreeImage.final ws in
    SiliconExecution.physical /\
    Install.accepted TreeHost.service (HostModule.initial g) (HostModule.directory g)
      Receipt.cap TreeWasm.binary (HostModule.file g) (HostModule.imports g)
      (HostModule.exports g) (HostModule.bindings g) TreeHost.built /\
    TreeImage.seed TreeImage.firmware xs n ys=Some s /\
    TreeLoop.runs s t /\
    exists a z,
      TreePath.rows 0 s 0 t a /\
      Closed.run engine (cycles a) (start xs n ys) idle PhysicalState.empty=Some z /\
      N.of_nat (Closed.clocks z)=TreePath.clocks a /\ outcome z ws /\
      GateDialogue.exact engine (cycles a) (start xs n ys) idle z net.
  Proof.
    intros s ws t. destruct (TreeImage.boot xs n ys) as [I P].
    refine (conj SiliconExecution.checked (conj TreeHost.admitted
      (conj I (conj (TreeLoop.execution _ _ P) _)))).
    destruct (TreePath.total _ _ P) as [a [R [z [D [S [V [W C]]]]]]].
    exists a,z. split;[exact R|]. split;[exact D|]. split;[exact C|].
    split;[exact (conj S (conj V W))|].
    exact (GateDialogue.executable _ _ _ _ _ _ Routed.ground PowerInstance.edge D).
  Qed.
  Lemma unique z xs ys:outcome z xs -> outcome z ys -> xs=ys.
  Proof.
    intros [_ [_ X]] [_ [_ Y]]. unfold TreeImage.final in X,Y.
    rewrite X in Y. injection Y as E. exact (TreeCompare.sequence _ TreeCompare.number _ _ E).
  Qed.
  Lemma decided xs n ys k z:
    Closed.run engine k (start xs n ys) idle PhysicalState.empty=Some z ->
    outcome z (Request.prepare (xs,n,ys)).
  Proof.
    intro E. destruct (complete xs n ys) as [_ [_ [_ [_ [a [w [_ [D [_ [O _]]]]]]]]]].
    destruct (Closed.exact_run _ _ _ _ _ _ _ D GateDialogue.cold) as [U _].
    destruct (Closed.exact_run _ _ _ _ _ _ _ E GateDialogue.cold) as [_ T].
    specialize (U _ _ (T (fun _=>0%nat))). now subst z.
  Qed.
  Theorem exact xs n ys ws:delivers xs n ys ws <->
    Sapling.eval (TreeBoot.input xs n ys) TreeBoot.program (TreeBoot.bytes ws).
  Proof.
    rewrite TreeBoot.exact. split.
    - intros [k [z [D V]]]. exact (unique _ _ _ V (decided _ _ _ _ _ D)).
    - intros ->. destruct (complete xs n ys) as [_ [_ [_ [_ [a [w [_ [D [_ [O _]]]]]]]]]].
      exists (cycles a),w. now split.
  Qed.
  Definition observed xs n ys rho p ws:=
    exists ps z,pins xs n ys (GateDialogue.history net (Sequential.tick net rho p) ps) z /\
      outcome z ws.
  Theorem wires xs n ys rho (p:Processor.inputs) ws:Bits.single (p Hardware.RstN)=false ->
    (observed xs n ys rho p ws <-> delivers xs n ys ws).
  Proof.
    intro C. destruct (complete xs n ys) as [_ [_ [_ [_ [a [w [_ [D [_ [O G]]]]]]]]]].
    destruct (G rho p C) as [U V]. split.
    - intros [ps [z [P J]]]. rewrite (U _ _ P) in J. exists (cycles a),w. now split.
    - intro E. apply exact,TreeBoot.exact in E. subst ws.
      eexists _,w. split;[apply (V (fun _=>0%nat))|exact O].
  Qed.
  Theorem bad_catalog xs n ys rho (p:Processor.inputs):Bits.single (p Hardware.RstN)=false ->
    (observed xs n ys rho p [6] <-> CatalogBytes.decode n ys=None).
  Proof. intro Z. rewrite wires by exact Z. rewrite exact. apply TreeBoot.invalid_wire. Qed.

  Section Agreement.
    Context {hf:eqtype.Equality.type} (h:host hf) (x:eqtype.Equality.sort (host_state h))
      (s:store_record (eqtype.Equality.sort hf)) (d:Catalog.directory) (e:Claims.env)
      (xs:list N) (n:N) (ys:list N) (rho:Valuation.t) (p:Processor.inputs).
    Hypothesis C:CatalogBytes.decode n ys=Some e.
    Hypothesis K:Claims.synced s d e.
    Hypothesis Z:Bits.single (p Hardware.RstN)=false.
    Theorem classified ws:observed xs n ys rho p ws <->
      exists u,TreeBoot.correct h s d e xs u /\ TreeBoot.answer u=ws.
    Proof.
      rewrite wires by exact Z. rewrite exact. exact (TreeBoot.all_inputs h x s d e xs n ys C K ws).
    Qed.
    Theorem rejected r:observed xs n ys rho p [Receipt.code r] <->
      Install.rejected h s d Receipt.cap xs r \/
      (r=Install.Exhausted /\ exists b is es us,
        TreeBoot.correct h s d e xs (Compact.Prepared b is es us) /\ TreeBoot.extra b us).
    Proof.
      rewrite wires by exact Z. rewrite exact. exact (TreeBoot.rejection h x s d e xs n ys C K r).
    Qed.
    Theorem accepted rest:observed xs n ys rho p (0::rest) <->
      exists b is es us,TreeBoot.correct h s d e xs (Compact.Prepared b is es us) /\
        Declarations.len (Journal.rows b us)<=Receipt.events /\
        rest=Journal.start b::Journal.stream (Journal.rows b us).
    Proof.
      rewrite wires by exact Z. rewrite exact. exact (TreeBoot.acceptance h x s d e xs n ys C K rest).
    Qed.
  End Agreement.
End TreeDelivery.
