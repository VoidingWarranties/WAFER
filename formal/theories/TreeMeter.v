(* SPDX-License-Identifier: Apache-2.0 *)
(* Small certificates of the exact running time on concrete inputs.
   The binary recursion keeps VM stack usage logarithmic. A certificate
   must stop at its last operation, with no intermediate halt. *)
From WAFER Require Export TreeControl.
From Coq Require Import List NArith PeanoNat Bool Lia.
Import ListNotations.
Module TreeMeter.
  Import TreeStore TreeControl.
  Local Open Scope N_scope.
  Definition segment:=N->store->option (N*store).
  Definition once:segment:=fun k s=>
    if active k then match move (instruction k) s with
      | Some (t,z)=>if small k z then Some (next k z,t) else None
      | _=>None end else None.
  Definition compose (a b:segment):segment:=fun k s=>
    match a k s with
    | Some (Npos j,t)=>b (Npos j) t
    | _=>None end.
  Fixpoint walk (p:positive):segment:=match p with
    | xH=>once
    | xO q=>let f:=walk q in compose f f
    | xI q=>let f:=walk q in compose (compose f f) once end.
  Definition halts n s:=match n with
    | 0=>false
    | Npos p=>match walk p 0 s with Some (0,_)=>true|_=>false end end.
  Section Soundness.
    Variable rows:N->store->N->store->N->Prop.
    Hypothesis unit:forall k s z t,active k=true -> move (instruction k) s=Some (t,z) ->
      small k z=true -> rows k s (next k z) t 1.
    Hypothesis join:forall k s j u i t a b,j<>0 ->
      rows k s j u a -> rows j u i t b -> rows k s i t (a+b).
    Definition exact (f:segment) n:=forall k s i t,f k s=Some (i,t) -> rows k s i t n.
    Lemma one:exact once 1.
    Proof.
      intros k s i t. unfold once. destruct (active k) eqn:A;[|discriminate].
      destruct (move _ _) as [[b z]|] eqn:M;[|discriminate].
      destruct (small k z) eqn:L;[|discriminate].
      intro H. injection H as <- <-. exact (unit _ _ _ _ A M L).
    Qed.
    Lemma pair f g a b:exact f a -> exact g b -> exact (compose f g) (a+b).
    Proof.
      intros X Y k s i t. unfold compose. destruct (f k s) as [[[|j] u]|] eqn:E;try discriminate.
      intro K. exact (join k s (Npos j) u i t a b ltac:(discriminate) (X _ _ _ _ E) (Y _ _ _ _ K)).
    Qed.
    Lemma many p:exact (walk p) (Npos p).
    Proof.
      induction p as [p IH|p IH|];cbn [walk].
      - replace (Npos (xI p)) with (Npos p+Npos p+1) by lia. apply pair;[apply pair|apply one];assumption.
      - replace (Npos (xO p)) with (Npos p+Npos p) by lia. now apply pair.
      - apply one.
    Qed.
    Theorem checked n s:halts n s=true -> exists t,rows 0 s 0 t n.
    Proof.
      destruct n as [|p];[discriminate|]. unfold halts.
      destruct (walk p 0 s) as [[[|j] t]|] eqn:C;try discriminate.
      intro. exists t. now apply many.
    Qed.
  End Soundness.
End TreeMeter.
