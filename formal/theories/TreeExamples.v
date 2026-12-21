(* SPDX-License-Identifier: Apache-2.0 *)
(* Independent, executable examples of the universally proved path.
   Every proof starts from the candidate and catalog bytes. *)
From WAFER Require Export TreePilot TagCases SampleImage.
From Coq Require Import List NArith PeanoNat Bool Lia.
Import ListNotations.
Module TreeExamples.
  Import TreePilot.
  Local Open Scope N_scope.
  Definition short xs:=(Declarations.len xs<=?BootMemory.limit) && forallb (fun x=>x<?256) xs.
  Lemma blob xs:short xs=true -> BootMemory.blob xs.
  Proof.
    unfold short. rewrite andb_true_iff,N.leb_le,forallb_forall.
    intros [A B]. split;[exact A|]. apply Forall_forall. intros x H. apply N.ltb_lt,B,H.
  Qed.
  Definition check xs n ys k:=
    short xs && (n<?2^32) && short ys && TreeDuration.measured xs n ys k.
  Lemma valid xs n ys k:check xs n ys k=true -> certified xs n ys k.
  Proof.
    unfold check. rewrite !andb_true_iff,N.ltb_lt. intros [[[A B] C] D].
    exact (conj (conj (blob _ A) (conj B (blob _ C))) D).
  Qed.
  Definition plus:=[EchoCheck.Seen (Some ([97;100;100],[])) 286 0 (Some 42) []].
  Ltac accept:=apply execution;[apply valid|];vm_compute;reflexivity.
  Ltac deny:=apply rejected;[apply valid| |intros;discriminate];vm_compute;reflexivity.
  Theorem addition:demo SampleImage.bytes 0 [] 2030540 plus.
  Proof. accept. Qed.
  Theorem padded:demo BootCases.padded 0 [] 635142 [].
  Proof. accept. Qed.
  Definition session e n:=demo (RapidBoot.bytes e) (RapidBoot.count e) (RapidBoot.catalog e) n.
  Theorem aliases:session EchoEdges.aliases 6910348 EchoEdges.writes.
  Proof. unfold session. accept. Qed.
  Theorem callbacks:session EchoEdges.hosted 13998298 EchoEdges.traffic.
  Proof. unfold session. accept. Qed.
  Theorem hidden:session TagCases.trap 3237194 TagCases.effects /\
    release TagCases.effects=false.
  Proof. split;[unfold session;accept|reflexivity]. Qed.
  Theorem truncated:refusal BootCases.unfinished 0 [] 1107658 (TreeStage.Reject Install.BadBytes).
  Proof. deny. Qed.
  Theorem extension:refusal BootCases.extension 0 [] 1338809 (TreeStage.Reject Install.BadBytes).
  Proof. deny. Qed.
  Theorem invalid:refusal BootCases.invalid 0 [] 799450 (TreeStage.Reject Install.Invalid).
  Proof. deny. Qed.
  Theorem missing:refusal BootCases.external 0 [] 1049027 (TreeStage.Reject Install.Unlinked).
  Proof. deny. Qed.
  Theorem segment:refusal BootCases.segment 0 [] 1211879 (TreeStage.Reject Install.Segment).
  Proof. deny. Qed.
  Theorem workspace:refusal BootCases.over 0 [] 1305314 (TreeStage.Reject Install.Exhausted).
  Proof. deny. Qed.
  Theorem catalog:refusal Binary.preamble 1 [] 2806 TreeStage.BadCatalog.
  Proof. deny. Qed.
  Example changed:
    TreeMeter.halts 12515 (TreeImage.initial [] 0 [])=false /\
    TreeMeter.halts 12517 (TreeImage.initial [] 0 [])=false /\
    verify SampleImage.bytes 0 [] [EchoCheck.Seen (Some ([97;100;100],[])) 286 0 (Some 43) []]=false.
  Proof. vm_compute. now repeat split. Qed.
End TreeExamples.
