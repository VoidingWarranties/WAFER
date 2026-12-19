(* SPDX-License-Identifier: Apache-2.0 *)
(* Check both circuit interpretations independently. Resolution witnesses
   are hints for the mismatch formula reconstructed here. *)
From Sable Require Export GuardFile GuardNext Compare.
From Sable Require Import GuardData.
From Coq Require Import List Bool ZArith Lia Uint63.
Import ListNotations.
Module GuardCheck.
  Local Open Scope uint63_scope.
  Definition graph:=Cut.as_list Cut.decode GuardData.circuit.
  Definition gold:=Cut.as_list (fun x=>x) GuardData.gold.
  Definition mapped:=Cut.as_list (fun x=>x) GuardData.mapped.
  Definition cert:=Resolution.Cert (GuardData.conflict+1) GuardData.resolution GuardData.conflict.
  Definition base (f:BitNet.frame):Valuation.t:=fun i=>
    match Z.to_nat (to_Z i) with O=>true|S O=>false|S (S j)=>f j end.
  Lemma wf f : Valuation.wf (base f).
  Proof. split;[reflexivity|discriminate]. Qed.
  Definition literal i:=Cut.code (2*(i+2)).
  Definition source i:=if Nat.ltb i 267 then Some (literal i) else None.
  Definition valid i:=
    Aig.prior Cut.last (literal i) && Lit.is_pos (literal i) &&
    Nat.eqb (Z.to_nat (to_Z (Lit.blit (literal i)))) (S (S i)).
  Example pin_map : forallb valid (seq 0 267)=true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma pin f rho :
    Aig.agrees Cut.last rho (base f) ->
    forall i,Aig.represents rho (source i) (f i).
  Proof.
    intros A i. unfold source. destruct (Nat.ltb_spec i 267) as [L|L];[|exact I].
    pose proof (proj1 (forallb_forall _ _) pin_map i (proj2 (in_seq 267 0 i) ltac:(lia))) as V.
    unfold valid in V. rewrite !andb_true_iff,Nat.eqb_eq in V. destruct V as [[P E] R].
    change (Aig.value rho (literal i)=f i). rewrite (Aig.reads_agree _ _ _ _ A P).
    unfold Aig.value,Lit.interp,Var.interp,base. now rewrite E,R.
  Qed.
  Definition backend:=Aig.algebra (Aig.index graph).
  Definition circuit:=flat_map (BitNet.flatten backend source) GuardLogic.all.
  Definition synthesized:=Aiger.execute backend GuardFile.chip source.
  Example causal:Aig.ordered Cut.last graph=true.
  Proof. vm_compute. reflexivity. Qed.
  Example source_check:Cut.compare circuit gold=true.
  Proof. vm_compute. reflexivity. Qed.
  Example net_check:Cut.compare synthesized mapped=true.
  Proof. vm_compute. reflexivity. Qed.
  Example miter:Compare.check graph gold mapped GuardData.mismatch cert=true.
  Proof. vm_compute. reflexivity. Qed.
  Local Opaque graph gold mapped cert GuardLogic.all GuardFile.chip.
  Theorem edge f :
    Aiger.simulate GuardFile.chip f=
      GuardMode.edge (GuardWords.state f) (GuardWords.input f).
  Proof.
    destruct (Aig.realizable _ _ causal (base f)) as [rho [S A]].
    pose proof (Aig.wf_agree Cut.last _ _ eq_refl (wf f) A) as W.
    pose proof (Aig.implements _ _ W S) as B.
    pose proof (BitNet.verified GuardLogic.all _ _ _ _ B (pin f rho A)) as X.
    pose proof (Aiger.implements _ _ B GuardFile.chip _ _ (pin f rho A)) as Y.
    rewrite <-(Cut.compare_ok _ _ _ Y _ net_check),
      <-(Compare.equivalent _ _ _ _ _ miter rho W S),
      (Cut.compare_ok _ _ _ X _ source_check).
    apply GuardNext.edge.
  Qed.
  Theorem netlist :
    GuardFile.bytes=GuardFile.listing GuardFile.chip /\
    Aiger.valid GuardFile.chip=true /\
    forall f,Aiger.simulate GuardFile.chip f=
      GuardMode.edge (GuardWords.state f) (GuardWords.input f).
  Proof. exact (conj GuardFile.exact (conj GuardFile.acyclic edge)). Qed.
End GuardCheck.
