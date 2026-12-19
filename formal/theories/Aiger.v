(* SPDX-License-Identifier: Apache-2.0 *)
(* Synchronous ASCII AIGER subset. A positive literal 2j selects
   variable j, 2j+1 selects its complement. Slot zero is false. Inputs
   precede unconstrained latches, then acyclic two-input ANDs. *)
From Sable Require Export Cut.
From Coq Require Import List Bool ZArith Uint63.
Import ListNotations Blast.
Module Aiger.
  Local Open Scope uint63_scope.
  Record net:= Net {
    inputs:nat; latches:nat; outputs:nat;
    gates:list (int*int); terminals:list int
  }.
  Definition entry w:=(inputs w+latches w)%nat.
  Definition depth w:=(entry w+length (gates w))%nat.
  Definition var (lit:int):=lit >> 1.
  Fixpoint ordered high (gs:list (int*int)):=
    match gs with
    | []=>true
    | (x,y)::gs=> (y<=?x) && (var x<=?high) && ordered (high+1) gs
    end.
  Definition valid w:=
    Nat.ltb (depth w) 8192 &&
    Nat.eqb (length (terminals w)) (latches w+outputs w) &&
    ordered (Cut.code (entry w)) (gates w) &&
    forallb (fun i=>var i<=?Cut.code (depth w)) (terminals w).
  Section Evaluate.
    Context {T:Type} (a:Algebra T).
    Definition read high xs i:=
      let v:=nth (Z.to_nat (to_Z (high-var i))) xs (k a false) in
      if i land 1 =? 1 then flip a v else v.
    Fixpoint visit (gs:list (int*int)) high xs:=
      match gs with
      | []=>xs
      | (x,y)::gs=>visit gs (high+1) (meet a (read high xs x) (read high xs y)::xs)
      end.
    Definition execute w f:=
      let start:=map f (rev (seq 0 (entry w)))++[k a false] in
      let end_:=visit (gates w) (Cut.code (entry w)) start in
      map (read (Cut.code (depth w)) end_) (terminals w).
  End Evaluate.
  Definition digital:= {|k:=fun b=>b;flip:=negb;meet:=andb|}.
  Definition simulate w f:=execute digital w f.
  Section Proofs.
    Context {T:Type} (a:Algebra T) (D:T->bool->Prop) (A:Sound a D).
    Lemma get xs ys : Forall2 D xs ys -> forall n,D (nth n xs (k a false)) (nth n ys false).
    Proof.
      induction 1;intros [|n];cbn [nth];try assumption;try apply IHForall2;apply k_ok,A.
    Qed.
    Lemma lookup high xs ys : Forall2 D xs ys ->
      forall i,D (read a high xs i) (read digital high ys i).
    Proof.
      intros R i. unfold read. destruct (_ =? _);[apply (flip_ok _ _ A)|];apply get,R.
    Qed.
    Lemma evaluation gs high xs ys : Forall2 D xs ys ->
      Forall2 D (visit a gs high xs) (visit digital gs high ys).
    Proof.
      revert high xs ys. induction gs as [|[x y] gs IH];intros high xs ys R;[exact R|].
      apply IH. constructor;[|exact R]. apply (meet_ok _ _ A);apply lookup,R.
    Qed.
    Theorem implements w f g : (forall i,D (f i) (g i)) ->
      Forall2 D (execute a w f) (simulate w g).
    Proof.
      intro X. unfold simulate,execute.
      assert (I:Forall2 D (map f (rev (seq 0 (entry w)))++[k a false])
         (map g (rev (seq 0 (entry w)))++[false])).
      { apply Forall2_app.
        - induction (rev (seq 0 (entry w)));cbn [map];constructor;auto.
        - constructor;[apply k_ok,A|constructor]. }
      pose proof (evaluation (gates w) (Cut.code (entry w)) _ _ I) as E.
      induction (terminals w);cbn [map];constructor;[apply lookup,E|assumption].
    Qed.
  End Proofs.
End Aiger.
