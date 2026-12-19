(* SPDX-License-Identifier: Apache-2.0 *)
(* Headerless board/sable.bin with each three-byte record zero-extended
   to the eight-byte transport of the read-only word elaborator. *)
From Sable Require Export BoardReplay.
From Coq Require Import List NArith Bool ZArith Uint63.
From Coq Require PArray.
Import ListNotations BoardReplay.
Declare ML Module "sable_data.words".
Module BoardImage.
  Module A:=Coq.Array.PArray.
  Local Open Scope N_scope.
  SableWords raw "build/rocq/board.words".
  Definition byte w:=Z.to_N (Uint63.to_Z (w land 255)%uint63).
  Definition unpack w:=Pins (byte w) (byte (w>>8)%uint63) (byte (w>>16)%uint63).
  Fixpoint decode n i rev:=match n with
    | O=>rev
    | S k=>let j:=(i-1)%uint63 in decode k j (unpack (A.get raw j)::rev) end.
  Definition samples:=decode (Z.to_nat (Uint63.to_Z (A.length raw))) (A.length raw) [].
  Theorem length:N.of_nat (List.length samples)=31233.
  Proof. vm_compute. reflexivity. Qed.
  Theorem outputs:checked samples=true.
  Proof. vm_compute. reflexivity. Qed.
  Theorem fetched:coverage samples=true.
  Proof. vm_compute. reflexivity. Qed.
  Theorem trapped:last (map expect samples) (0,0,0)=(1,96,252).
  Proof. vm_compute. reflexivity. Qed.
  (* Pair an offer with READY on the following edge. Include both wait
     states in the window, retaining just the accepted write beats. *)
  Definition acknowledged (p:Peripheral.lanes*word):=
    let '(b,f,oe):=fst p in let a:=snd p in
    negb (reset a) && N.testbit (ctl a) 0 && N.testbit f 2.
  Definition packet (pins:list Peripheral.lanes):=
    map fst (filter acknowledged (firstn 15 (combine
      (skipn (N.to_nat 31121) pins) (skipn (N.to_nat 31122) samples)))).
  Definition answers (pins:list Peripheral.lanes):=
    packet pins=(242,12,252)::map (fun x=>(x,4,252)) [0;0;0;0;42;0;0;0;0;0;0;0] /\
    nth_error pins (N.to_nat 31137)=Some (0,32,252) /\
    map reset (firstn 4 (skipn (N.to_nat 31138) samples))=[true;true;true;true] /\
    last pins (0,0,0)=(1,96,252).
  Theorem results:answers (map expect samples).
  Proof. vm_compute. now repeat split. Qed.
  Theorem observed b R:RouteScene.read b -> Connectivity.interpretation R ->
    forall q p h u,MacroRun.interval b R q (stream samples p) h u ->
      answers (BoardReplay.samples h).
  Proof.
    intros B H q p h u M.
    rewrite (proj2 (metal _ _ _ B H outputs q p) _ _ M). exact results.
  Qed.
  Example inverted:checked (Pins 2 26 1::tl samples)=false.
  Proof. vm_compute. reflexivity. Qed.
  Definition exact xs:=
    N.of_nat (List.length xs)=31233 /\
    last (map expect xs) (0,0,0)=(1,96,252) /\
    (forall x,x<256 -> N.testbit (mask xs) x=Choice.recognized (Choice.classify x)) /\
    List.length (filter Choice.admitted_byte Choice.all)=172%nat /\
    exists b,MetalProof.package b /\
      covers b (fun p q=>Contact.possible p q=true) xs /\
      forall R,Connectivity.interpretation R -> covers b R xs.
  Theorem routed:exact samples.
  Proof.
    refine (conj length (conj trapped (conj (opcodes _ fetched) (conj Choice.listed _)))).
    destruct MetalProof.routed as [b P]. exists b. split;[exact P|].
    split;[exact (metal _ _ _ (proj1 P) Connectivity.possible_interpretation outputs)|].
    intros R H. exact (metal _ _ _ (proj1 P) H outputs).
  Qed.
End BoardImage.
