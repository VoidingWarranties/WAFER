(* SPDX-License-Identifier: Apache-2.0 *)
(* A sequence of n commands needs at most 3*n/7 + 1 new slots from
   the boot entry. This bound is independent of the collector, heap
   sharing, input structure and returns from the interpreter. *)
From Sable Require Export TreeBudget.
From Coq Require Import List NArith PeanoNat Bool Lia.
Import ListNotations.
Module TreeReserve.
  Import TreeArena TreeControl.
  Local Open Scope N_scope.
  Definition growth (op:N):=if op<?128 then match op with
    | 2|3|4|9|10=>1|_=>0 end else 1.
  Definition credit (k:N):=match k with
    | 4|16|18|38|40|52=>1
    | 2=>3
    | 10|34|42|54|58|62|96=>4
    | 46=>5
    | 6=>6
    | 0|20|22|44|60=>7
    | 32|48=>8
    | 12|14=>9
    | 24|26|28|30=>12
    | _=>0 end.
  Definition check k z:=
    negb (active k && small k z) ||
    (7*growth (instruction k)+credit (next k z)<=?credit k+3).
  Definition scan:=forallb (fun k=>forallb (fun z=>check (N.of_nat k) (N.of_nat z))
    (seq 0 9)) (seq 0 97).
  Lemma table:scan=true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma transfer k z:active k=true -> small k z=true ->
    7*growth (instruction k)+credit (next k z)<=credit k+3.
  Proof.
    intros A B.
    assert (K:In (N.to_nat k) (seq 0 97)).
    { apply in_seq. unfold active in A.
      rewrite orb_true_iff,andb_true_iff,N.leb_le,N.eqb_eq in A. unfold ret in A. lia. }
    assert (Z:In (N.to_nat z) (seq 0 9)).
    { apply in_seq. unfold small in B. destruct (k=?ret);apply N.leb_le in B;lia. }
    pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) table _ K) _ Z) as V.
    unfold check in V. rewrite !N2Nat.id,A,B in V. now apply N.leb_le.
  Qed.
  Lemma added op a b z:TreeArena.execute op a=Some (b,z) -> usage b<=usage a+growth op.
  Proof.
    destruct a as [h d r]. unfold TreeArena.execute,growth. cbn [ram data words].
    destruct (op<?128);[|destruct (op<?256);[|discriminate]].
    2:{ intro E. injection E as <- <-. unfold usage,size,depth. cbn [ram data words length]. lia. }
    destruct op as [|[[[[]|[]|]|[[]|[]|]|]|[[[]|[]|]|[[]|[]|]|]|]].
    all:repeat match goal with
      | |- context[match ?xs with nil=>_|cons _ _ =>_ end]=>destruct xs
      | |- context[if ?c then _ else _]=>destruct c end;try discriminate.
    all:intros E;injection E as <- <-;unfold usage,size,depth,TreeHeap.top;
      cbn [ram data words TreeHeap.add length];lia.
  Qed.
  Lemma bounded gc k a b z:active k=true -> small k z=true ->
    move gc (instruction k) a=Some (b,z) ->
    7*usage b+credit (next k z)<=7*usage a+credit k+3.
  Proof.
    intros A B M. pose proof (transfer k z A B) as T.
    unfold move in M. pose proof (added _ _ _ _ M) as L.
    destruct (gc _ _);[pose proof (reclaimed a)|];lia.
  Qed.
  Section Limit.
    Context (gc:TreeArena.policy) (cap:N).
    Local Notation walk:=(TreeBudget.walk gc cap).
    Theorem enough k s i t n (T:TreePath.rows k s i t n):
      forall a,relates a s -> 7*usage a+credit k+3*n<=7*cap ->
      exists b,walk (N.to_nat n) k a=Some (i,b) /\ relates b t /\
        7*usage b+credit i<=7*usage a+credit k+3*n.
    Proof.
      induction T as [k s z t A M B|k s j u i t n m J X IH Y KH];intros a R L.
      - pose proof (service gc (instruction k) a s R) as H.
        rewrite M in H. destruct (move _ _ _) as [[b q]|] eqn:F;[|contradiction].
        destruct H as [G E]. cbn [fst snd] in G,E. subst q.
        pose proof (bounded _ _ _ _ _ A B F) as U.
        exists b. split.
        + change (walk 1%nat k a=Some (next k z,b)).
          cbn [TreeBudget.walk]. unfold TreeBudget.store.
          rewrite A,F,(proj2 (N.leb_le (usage b) cap) ltac:(lia)),B. now rewrite orb_true_r.
        + split;[exact G|lia].
      - destruct (IH _ R ltac:(lia)) as [b [E [G D]]].
        destruct (KH _ G ltac:(lia)) as [c [F [H Q]]].
        exists c. split;[now rewrite N2Nat.inj_add,(TreeBudget.append _ _ _ _ _ _ _ E J)|].
        split;[exact H|lia].
    Qed.
  End Limit.
End TreeReserve.
