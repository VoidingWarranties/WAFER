(* SPDX-License-Identifier: Apache-2.0 *)
(* A tighter alternative to the uniform reserve bound. Keep a lower
   bound on free slots while executing the mathematical store. A
   node allocation consumes two arguments and produces one index,
   so it preserves the sum of stack depth and allocated heap slots. *)
From Sable Require Export TreeDuration.
From Coq Require Import List NArith PeanoNat Bool Lia.
Import ListNotations.
Module TreeLedger.
  Import TreeControl TreeArena.
  Local Open Scope N_scope.
  Definition occupied a:=size a+depth a.
  Lemma lowered a:occupied (collect a)<=occupied a.
  Proof.
    unfold occupied,size,depth,collect. cbn [ram words data]. rewrite map_length.
    unfold TreeHeap.top,TreeHeap.compact.
    pose proof (TreeHeap.smaller (ram a) (TreeHeap.roots (data a))). lia.
  Qed.
  Definition pay (op r:N):=
    let spend:=match r with 0=>None|Npos p=>Some (N.pred (Npos p)) end in
    if op<?128 then match op with
    | 0|1|12=>Some (N.succ r)
    | 2|3|4|9=>spend
    | _=>Some r end else spend.
  Lemma charge op r q a b z:pay op r=Some q -> execute op a=Some (b,z) ->
    occupied b+q<=occupied a+r.
  Proof.
    destruct a as [h d w]. unfold execute,pay. cbn [ram data words].
    destruct (op<?128);[|destruct (op<?256);[|intros _;discriminate]].
    2:{ destruct r;[discriminate|]. injection 1 as <-. injection 1 as <- <-.
        unfold occupied,size,depth. cbn [ram data words length]. lia. }
    destruct op as [|[[[[]|[]|]|[[]|[]|]|]|[[[]|[]|]|[[]|[]|]|]|]].
    all:repeat match goal with
      | |- context[match ?xs with nil=>_|cons _ _=>_ end]=>destruct xs
      | |- context[if ?c then _ else _]=>destruct c end;intros P M;try discriminate.
    all:try (destruct r;[discriminate|]).
    all:injection P as <-;injection M as <- <-;unfold occupied,size,depth,TreeHeap.top;
      cbn [ram data words TreeHeap.add length];lia.
  Qed.
  Definition segment:=N->TreeStore.store->N->option (N*TreeStore.store*N).
  Definition once:segment:=fun k s r=>
    if active k then
      let op:=instruction k in match TreeStore.move op s with
      | Some (t,z)=>if small k z then match pay op r with
        | Some q=>Some (next k z,t,q) | None=>None end else None
      | None=>None end
    else None.
  Definition compose (f g:segment):segment:=fun k s r=>
    match f k s r with
    | Some (Npos j,u,q)=>g (Npos j) u q
    | _=>None end.
  Fixpoint walk (p:positive):segment:=match p with
    | xH=>once
    | xO q=>let f:=walk q in compose f f
    | xI q=>let f:=walk q in compose (compose f f) once end.
  Section Bounds.
    Context (gc:policy) (cap:N).
    Definition exact (f:segment) m:=forall k s r i t q,
      f k s r=Some (i,t,q) ->
      forall a,relates a s -> occupied a+r<=cap ->
      exists b,TreeBudget.walk gc cap (N.to_nat m) k a=Some (i,b) /\
        relates b t /\ occupied b+q<=cap.
    Lemma one:exact once 1.
    Proof.
      intros k s r i t q. unfold once. destruct (active k) eqn:A;[|discriminate].
      destruct (TreeStore.move _ _) as [[u z]|] eqn:M;[|discriminate].
      destruct (small k z) eqn:B;[|discriminate].
      destruct (pay _ _) as [v|] eqn:G;[|discriminate].
      injection 1 as <- <- <-. intros a R L.
      pose proof (service gc (instruction k) a s R) as H.
      rewrite M in H. destruct (move _ _ _) as [[b y]|] eqn:F;[|contradiction].
      destruct H as [D E]. cbn [fst snd] in D,E. subst y.
      assert (J:occupied b+v<=cap).
      { unfold move in F. pose proof (charge _ _ _ _ _ _ G F).
        destruct (gc _ _);[pose proof (lowered a)|];lia. }
      exists b. split;[|exact (conj D J)].
      change (TreeBudget.walk gc cap 1%nat k a=Some (next k z,b)).
      cbn [TreeBudget.walk]. unfold TreeBudget.store.
      assert (U:usage b<=cap) by (unfold usage;unfold occupied in J;lia).
      rewrite A,F,(proj2 (N.leb_le _ _) U),B. now rewrite orb_true_r.
    Qed.
    Lemma pair f g a b:exact f a -> exact g b -> exact (compose f g) (a + b).
    Proof.
      intros X Y k s r i t q. unfold compose.
      destruct (f k s r) as [[[[|j] u] v]|] eqn:E;try discriminate.
      intros K h R L. destruct (X _ _ _ _ _ _ E h R L) as [m [W [G Z]]].
      destruct (Y _ _ _ _ _ _ K m G Z) as [p [H D]].
      exists p. split;[|exact D]. rewrite N2Nat.inj_add.
      now rewrite (TreeBudget.append _ _ _ _ _ _ _ W ltac:(discriminate)).
    Qed.
    Lemma many p:exact (walk p) (Npos p).
    Proof.
      induction p as [p IH|p IH|];cbn [walk].
      - replace (Npos (xI p)) with (Npos p+Npos p+1) by lia. apply pair;[apply pair|apply one];assumption.
      - replace (Npos (xO p)) with (Npos p+Npos p) by lia. now apply pair.
      - apply one.
    Qed.
  End Bounds.
  Local Notation cap:=TreeProfile.cap.
  Local Notation gc:=TreeProfile.collect.
  Definition count xs n ys m:=
    let used:=2*TreeInit.cost xs ys in
    if used<=?cap then match m with
    | 0=>false
    | Npos p=>match walk p 0 (TreeImage.initial xs n ys) (cap-used) with
      | Some (0,_,_)=>true|_=>false end end else false.
  Definition measured xs n ys m:=
    if 7*TreeInit.cost xs ys+7+3*m<=?7*cap
    then TreeMeter.halts m (TreeImage.initial xs n ys)
    else count xs n ys m.
  Local Opaque TreeInit.start TreeImage.initial TreeInit.cost.
  Theorem bounded xs n ys m:TreeProfile.input xs n ys -> measured xs n ys m=true ->
    exists b,TreeBudget.accepted gc cap m (TreeInit.start xs n ys) b.
  Proof.
    intro X. unfold measured.
    destruct (7*TreeInit.cost xs ys+7+3*m<=?7*cap) eqn:C.
    - intro E. apply TreeDuration.bounded;[exact X|]. unfold TreeDuration.measured. now rewrite C.
    - unfold count. destruct (2*TreeInit.cost xs ys<=?cap) eqn:K;[|discriminate].
      apply N.leb_le in K. destruct m as [|p];[discriminate|].
      destruct (walk p 0 _ _) as [[[[|j] u] v]|] eqn:G;try discriminate.
      intro. destruct (TreeInit.certified xs n ys (TreeProfile.octets _ _ _ X)) as [R L].
      assert (B:occupied (TreeInit.start xs n ys)+(cap-2*TreeInit.cost xs ys)<=cap).
      { unfold occupied. unfold usage in L. lia. }
      destruct (many gc cap p _ _ _ _ _ _ G _ R B) as [b [W _]].
      assert (P:0<Npos p) by reflexivity.
      exists b. exact (conj (proj2 (TreeProfile.start _ _ _ X)) (conj P W)).
  Qed.
End TreeLedger.
