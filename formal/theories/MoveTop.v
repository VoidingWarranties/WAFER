(* SPDX-License-Identifier: Apache-2.0 *)
(* Both br and function return may transfer one result. The source
   address uses the old SP even though the same edge restores SP. *)
From Sable Require Export BranchJump.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Retire.
Module MoveTop.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module M:=ObjectPort.
  Module P:=StackPut.
  Definition has (v:option value) := match v with None=>false|Some _=>true end.
  Definition vals (v:option value) := match v with None=>[]|Some x=>[x] end.
  Definition cost (v:option value) := match v with None=>1%nat|Some _=>28%nat end.
  Definition save snap h (v:option value) :=
    match v with None=>snap|Some x=>StackPort.added snap h (Linear.raw x) end.
  Definition action s v :=
    if has v then (0 < s SP -> launched (step s) (M.header Values) (s SP-1) Push)
    else step s State=number Fetch.
  Lemma tail snap h xs ys :
    Operands.stack snap (h+N.of_nat (length xs)) (xs++ys) -> Operands.stack snap h ys.
  Proof.
    induction xs as [|x xs IH].
    - now rewrite N.add_0_r.
    - cbn [length app]. rewrite Nat2N.inj_succ. intros [_ [_ P0]].
      replace (h+N.succ (N.of_nat (length xs))-1) with (h+N.of_nat (length xs)) in P0 by lia.
      exact (IH P0).
  Qed.
  Lemma prefix snap a h xs ys :
    Operands.stack snap a (xs++ys) -> a=h+N.of_nat (length xs) ->
    Operands.stack snap h ys.
  Proof. intros P0 ->. exact (tail _ _ _ _ P0). Qed.
  Lemma pushed snap h v vs : Operands.stack snap h vs ->
    Operands.stack (save snap h v) (h+N.of_nat (length (vals v))) (vals v++vs).
  Proof.
    intro F. destruct v;[exact (Operands.pushed _ _ _ _ F)|]. now rewrite N.add_0_r.
  Qed.
  Lemma intact snap h v : Operands.intact snap (save snap h v) h.
  Proof. destruct v;[apply Operands.put|intros r a R A;reflexivity]. Qed.
  Theorem transfer rom mut snap s ph v vs h :
    ordinary s -> s State=number ph -> M.free ph ->
    Operands.stack snap (s SP) (vals v++vs) ->
    step s SP=h -> h+N.of_nat (length (vals v))<=s SP -> action s v ->
    exists t,path rom mut snap s (cost v) (save snap h v) t /\
      ordinary t /\ t State=number Fetch /\ fixed (step s) t /\
      t SP=h+N.of_nat (length (vals v)).
  Proof.
    intros O S [I [G H]] L K X V. destruct v as [x|].
    - pose proof (proj1 (Records.values _ (proj1 O))) as B0.
      change (h+1<=s SP) in X.
      destruct (Operands.popped _ _ _ _ L) as [D [F _]].
      destruct (StackPort.pull rom mut snap _ _ _ _ _ O S I G H
        (V ltac:(lia)) F) as [T [Q [A0 R]]].
      set (u:=StackPort.loaded s (Linear.raw x)).
      assert (Y0:u SP=h) by exact K.
      destruct (P.write rom mut snap u Push Logic.x (Linear.raw x) Q A0
         ltac:(discriminate) eq_refl ltac:(discriminate) (P.pushed _ A0) R ltac:(lia))
        as [P0 [O0 [S0 [M0 J]]]].
      rewrite Y0 in P0,M0. exists (StackPort.result u). split.
      + exact (join _ _ _ _ _ _ _ _ _ _ (omit _ _ _ _ _ _ _ _ T) P0).
      + split;[exact O0|]. split;[exact S0|]. split;[|exact M0].
        exact (Retire.trans _ _ _ (Retire.read _ _) J).
    - exists (step s). split;[exact (omit _ _ _ _ _ _ _ _ (pulse _ _ _ _ S G H))|].
      split;[apply normal;[exact O|now rewrite S]|]. split;[exact V|].
      split;[apply Retire.unchanged;intros;reflexivity|now rewrite N.add_0_r].
  Qed.

  Definition values v := v_to_e_list (vals v).
  Lemma constant v : const_list (values v)=true.
  Proof. destruct v;reflexivity. Qed.
  Lemma arity v : length (values v)=N.to_nat (flag (has v)).
  Proof. destruct v;reflexivity. Qed.
  Theorem branch v j (lh:lholed j) cont :
    reduce_simple
      [AI_label (N.to_nat (flag (has v))) cont
        (lfill lh (values v++[AI_basic (BI_br j)]))]
      (values v++cont).
  Proof.
    exact (@rs_br _ _ _ _ _ lh (constant v) (arity v)
      ltac:(destruct v;reflexivity)).
  Qed.
  Theorem returning v j (lh:lholed j) f :
    reduce_simple
      [AI_local (N.to_nat (flag (has v))) f (lfill lh (values v++[AI_basic BI_return]))]
      (values v).
  Proof.
    exact (@rs_return _ _ _ _ lh f (constant v) (arity v)
      ltac:(destruct v;reflexivity)).
  Qed.

  Module J:=BranchJump.
  Module O:=OpenLabel.
  Theorem jump rom mut snap s base v garbage vs n u b j loop dest :
    P.pending rom mut snap s base (vals v++garbage++vs) n u b Branch ->
    0 < s BP -> j<J.depth s -> u Aux=j ->
    CodePort.valid rom dest ->
    let h:=base+N.of_nat (length vs) in
    Snapshot.get snap 3 (J.slot s j)=Some (Records.label (Reader.pc dest) h loop (has v)) ->
    exists t,path rom mut snap s (n+14+cost v) (save snap h v) t /\
      at_pc rom (save snap h v) t dest base (vals v++vs) /\
      t CP=J.slot s j+flag loop /\ O.context s t.
  Proof.
    intros Q H D X V h L.
    pose proof (P.height _ _ _ _ _ _ _ _ _ _ Q) as K. rewrite !app_length,!Nat2N.inj_add in K.
    pose proof (Records.values _ (proj1 (P.normal _ _ _ _ _ _ _ _ _ _ Q))) as B0.
    assert (Y0:h<65536) by (unfold h;lia).
    pose proof (Records.address _ _ V) as A0.
    destruct (J.resolved _ _ _ _ _ _ _ _ _ _ _ Q H D X L
      (proj1 (Records.labels _ _ _ _ A0 Y0))) as [a [T [R [S [E [C0 [F [W Z]]]]]]]].
    assert (B1:0 < a CP < 32767).
    { pose proof (Records.control _ (proj1 R)). pose proof (proj1 (P.context _ _ _ _ _ _ _ _ _ _ Q)) as G.
      pose proof (Records.control _ (proj1 (P.normal _ _ _ _ _ _ _ _ _ _ Q))).
      unfold J.slot,J.depth in *. lia. }
    destruct (J.restore _ _ _ _ _ R S E A0 Y0 (proj2 B1)) as [PC0 [N [C1 [G A]]]].
    assert (Y1:Operands.stack snap h vs).
    { rewrite app_assoc in Z. apply (prefix _ _ _ _ _ Z).
      rewrite app_length,Nat2N.inj_add. rewrite !app_length,!Nat2N.inj_add in W. unfold h;lia. }
    rewrite !app_length,!Nat2N.inj_add in W.
    destruct (transfer rom mut snap a Label v (garbage++vs) h R S ltac:(M.free_state)
       Z N ltac:(unfold h;lia) A) as [t [U [R0 [S0 [[G0 F0] H0]]]]].
    pose proof (proj1 G0) as C2. exists t. split;[exact (join _ _ _ _ _ _ _ _ _ _ T U)|].
    split.
    - constructor.
      + constructor;[exact R0|exact S0|lia|]. split;[exact V|now rewrite F0].
      + rewrite H0,app_length,Nat2N.inj_add. unfold h. lia.
      + rewrite H0. exact (pushed _ _ _ _ Y1).
    - split;[now rewrite C2,C1,C0|]. exact (O.trans _ _ _ F (O.trans _ _ _ G (O.core _ _ G0))).
  Qed.
End MoveTop.
