(* SPDX-License-Identifier: Apache-2.0 *)
(* Cost certificate for the finite memory profile. Each storage
   operation is guarded. A successful count ends at the first halt.
   These are storage instructions, not bytecode or bus cycles. *)
From WAFER Require Export TreeInit TreeDelivery.
From Coq Require Import List PeanoNat NArith Bool Lia.
Import ListNotations.
Module TreeBudget.
  Import TreeArena TreeControl.
  Local Open Scope N_scope.
  Local Opaque move TreeStore.move usage active instruction next small.
  Section Limit.
    Context (gc:policy) (cap:N).
    Definition store op a:=match move gc op a with
      | Some (b,z)=>if usage b<=?cap then Some (b,z) else None
      | _=>None end.
    Fixpoint walk fuel k a:option (N*arena):=match fuel with
      | O=>Some (k,a)
      | S n=>if active k then
        match store (instruction k) a with
        | Some (b,z)=>
            let j:=next k z in
            if small k z && (negb (j=?0) || Nat.eqb n O) then walk n j b else None
        | _=>None end
        else None end.
    Lemma append n k a j b:walk n k a=Some (j,b) -> j<>0 ->
      forall m,walk (n+m) k a=walk m j b.
    Proof.
      revert k a. induction n as [|n IH];intros k a E G m.
      - cbn [walk] in E. injection E as <- <-. reflexivity.
      - cbn [walk] in E. cbn [Nat.add walk]. destruct (active k);[|discriminate].
        destruct (store _ _) as [[r z]|];[|discriminate].
        destruct (small k z);[|discriminate]. cbn [andb] in *.
        destruct (N.eqb_spec (next k z) 0) as [L|L].
        + destruct n;[|discriminate]. cbn [negb orb Nat.eqb walk] in E.
          injection E as <- <-. contradiction.
        + exact (IH _ _ E G m).
    Qed.
    Theorem enough k s i t n (T:TreePath.rows k s i t n):
      TreeStore.valid s -> forall a,relates a s -> usage a+n<=cap ->
      exists b,walk (N.to_nat n) k a=Some (i,b) /\
        relates b t /\ TreeStore.valid t /\ usage b<=usage a+n.
    Proof.
      induction T as [k s z t A M B|k s j u i t n m J X IH Y KH];intros V a R L.
      - pose proof (service gc (instruction k) a s R) as H.
        rewrite M in H. destruct (move _ _ _) as [[b q]|] eqn:F;[|contradiction].
        destruct H as [G E]. cbn [fst snd] in G,E. subst q.
        destruct (bounded _ _ _ _ _ _ R V F) as [W _].
        exists b. split.
        + change (walk 1%nat k a=Some (next k z,b)).
          cbn [walk]. unfold store. rewrite A,F,(proj2 (N.leb_le _ _) (N.le_trans _ _ _ W L)),B.
          now rewrite orb_true_r.
        + exact (conj G (conj (proj1 (TreeStore.bounded _ _ _ _ V M)) W)).
      - destruct (IH V _ R ltac:(lia)) as [b [E [G [U D]]]].
        destruct (KH U _ G ltac:(lia)) as [c [F [H [Z Q]]]].
        exists c. split;[now rewrite N2Nat.inj_add,(append _ _ _ _ _ E J)|].
        split;[exact H|]. split;[exact Z|lia].
    Qed.
    Theorem sound n k a i b:walk (S n) k a=Some (i,b) ->
      forall s,relates a s -> exists t,relates b t /\ TreePath.rows k s i t (N.of_nat (S n)).
    Proof.
      revert k a. induction n as [|n IH];intros k a C s R;
        cbn [walk] in C.
      all:destruct (active k) eqn:A;[|discriminate];
          unfold store in C;destruct (move _ _ _) as [[r z]|] eqn:M;[|discriminate];
          destruct (usage r<=?cap);[|discriminate];destruct (small k z) eqn:B;[|discriminate];
          pose proof (service gc (instruction k) a s R) as F;
          rewrite M in F;destruct (TreeStore.move _ _) as [[t v]|] eqn:T;[|contradiction];
          destruct F as [G E];cbn [fst snd] in G,E;subst v.
      - rewrite orb_true_r in C. injection C as <- <-.
        exists t. exact (conj G (TreePath.unit_row _ _ _ _ A T B)).
      - cbn [Nat.eqb andb] in C. rewrite orb_false_r in C.
        destruct (N.eqb_spec (next k z) 0) as [J|J];[discriminate|].
        destruct (IH _ _ C _ G) as [u [H D]].
        exists u. split;[exact H|]. replace (N.of_nat (S (S n))) with (1+N.of_nat (S n)) by lia.
        exact (TreePath.combine _ _ _ _ _ _ _ _ J (TreePath.unit_row _ _ _ _ A T B) D).
    Qed.
  End Limit.
  Lemma positive k s i t n:TreePath.rows k s i t n -> 0<n.
  Proof. induction 1;lia. Qed.
  Definition accepted gc cap n a b:=
    usage a<=cap /\ 0<n /\ walk gc cap (N.to_nat n) 0 a=Some (0,b).
  Theorem profile xs n ys a:relates a (TreeImage.initial xs n ys) ->
    exists count z,
      0<count /\
      Closed.run TreeBus.model (TreeDelivery.cycles count) (TreeDelivery.start xs n ys)
        Peripheral.Idle PhysicalState.empty=Some z /\
      N.of_nat (Closed.clocks z)=TreePath.clocks count /\
      TreeDelivery.outcome z (Request.prepare (xs,n,ys)) /\
      forall gc cap,
        (usage a+count<=cap -> exists b,accepted gc cap count a b) /\
        (forall m b,accepted gc cap m a b ->
          m=count /\ relates b (TreeImage.final (Request.prepare (xs,n,ys)))).
  Proof.
    intro R. destruct (TreeDelivery.complete xs n ys)
      as [_ [_ [_ [_ [q [z [T [D [K [O0 _]]]]]]]]]].
    pose proof (positive _ _ _ _ _ T) as P0.
    exists q,z. refine (conj P0 (conj D (conj K (conj O0 _)))).
    intros gc cap. split.
    - intro U. destruct (enough gc cap _ _ _ _ _ T (Forall_nil _) a R U) as [b [E _]].
      exists b. split;[lia|now split].
    - intros m b [_ [Q W]].
      destruct (N.to_nat m) as [|j] eqn:B;[lia|].
      destruct (sound _ _ _ _ _ _ _ W _ R) as [t [F H]].
      rewrite <-B,N2Nat.id in H.
      destruct (TreePath.run _ _ _ H) as [y [G [_ [_ [J L]]]]].
      destruct (Closed.exact_run _ _ _ _ _ _ _ D GateDialogue.cold) as [U _].
      destruct (Closed.exact_run _ _ _ _ _ _ _ G GateDialogue.cold) as [_ V].
      pose proof (U _ _ (V (fun _=>O%nat))) as I. subst y.
      split;[unfold TreePath.clocks in K,L;lia|].
      rewrite <-J,(proj2 (proj2 O0)) in F. exact F.
  Qed.
  Local Opaque TreeInit.start.
  Theorem sufficient xs n ys:TreeInit.input xs n ys ->
    let a:=TreeInit.start xs n ys in
    exists count z,
      Closed.run TreeBus.model (TreeDelivery.cycles count) (TreeDelivery.start xs n ys)
        Peripheral.Idle PhysicalState.empty=Some z /\
      N.of_nat (Closed.clocks z)=242+704*count /\
      TreeDelivery.outcome z (Request.prepare (xs,n,ys)) /\
      forall gc cap,
        (TreeInit.cost xs ys+count<=cap -> exists b,accepted gc cap count a b) /\
        (forall m b,accepted gc cap m a b ->
          m=count /\ relates b (TreeImage.final (Request.prepare (xs,n,ys)))).
  Proof.
    intro I. destruct (TreeInit.certified _ _ _ I) as [R C].
    destruct (profile _ _ _ _ R) as [q [z [_ [D [K [V W]]]]]].
    exists q,z. refine (conj D (conj K (conj V _))).
    intros gc cap. split;[intro U;apply (proj1 (W gc cap));lia|exact (proj2 (W gc cap))].
  Qed.
End TreeBudget.
