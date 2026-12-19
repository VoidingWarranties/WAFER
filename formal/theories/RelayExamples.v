(* SPDX-License-Identifier: Apache-2.0 *)
(* One physical macro can run the stateful conformance scripts
   through the external context and shared-store service. *)
From Sable Require Export RelayChain RelayTest RelayFunds ReleaseProof.
From Coq Require Import List NArith Bool.
Module RelayExamples.
  Import RelayCases.
  Definition scripts b R:=
    let runs:=RelayChain.session b R RelayTest.env in
    runs linking_commands /\ runs elem_commands /\ runs imports_commands /\ runs exports_commands.
  Theorem checked b R:RouteScene.read b -> Connectivity.interpretation R -> scripts b R.
  Proof.
    intros B H. pose proof (RelayChain.certified b R RelayTest.env) as K.
    exact (conj (K _ B H RelayFunds.linking RelayTest.linking)
      (conj (K _ B H RelayFunds.elem RelayTest.elem)
        (conj (K _ B H RelayFunds.imports RelayTest.imports)
          (K _ B H RelayFunds.exports RelayTest.exports)))).
  Qed.
  Theorem routed:TreeGuardEnd.physical /\ EndToEnd.firmware /\
    exists b,MetalProof.package b /\
      scripts b (fun p q=>Contact.possible p q=true) /\
      forall R,Connectivity.interpretation R -> ReleaseProof.implements b R /\ scripts b R.
  Proof.
    destruct ReleaseProof.sable as [P [F [b [B [_ A]]]]].
    split;[exact P|]. split;[exact F|]. exists b. split;[exact B|].
    split;[exact (checked _ _ (proj1 B) Connectivity.possible_interpretation)|].
    intros R H. exact (conj (A R H) (checked _ _ (proj1 B) H)).
  Qed.
End RelayExamples.
