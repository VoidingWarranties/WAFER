(* SPDX-License-Identifier: Apache-2.0 *)
(* The flat instruction reader agrees in both directions with the
   independent grammar used by the retirement proof. *)
From Sable Require Export Zones Consumption.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Reader.
Import Consumption.
Module FlatCode.
  Local Open Scope N_scope.
  Module Z0:=Zones.
  Definition target (op:nat->basic_instruction) := let! j:=idx in ret (op j).
  Definition table :=
    let! js:=vector32 idx in let! d:=idx in ret (BI_br_table js d).
  Definition indirect :=
    let! i:=idx in let! _:=expect 0 in ret (BI_call_indirect i).
  Definition tail x :=
    if x=?12 then target BI_br else
    if x=?13 then target BI_br_if else
    if x=?14 then table else
    if x=?15 then ret BI_return else
    if x=?16 then target BI_call else
    if x=?17 then indirect else
    match Primitive.identify x with Some f=>Primitive.fields f | None=>Reader.fail end.
  Definition parse := let! x:=byte in tail x.
  Lemma target_spec op a ins b :
    target op a=Some (ins,b) <-> exists j,u32 a=Some (N.of_nat j,b) /\ ins=op j.
  Proof.
    unfold target. rewrite then_read. split.
    - intros [j [z [E Y]]]. inversion Y;subst. exists j. now rewrite <-idx_spec.
    - intros [j [E ->]]. exists j,b. now rewrite idx_spec.
  Qed.
  Lemma targets js a b :
    many (length js) idx a=Some (js,b) <->
    BranchTable.targets js a=Some (map N.of_nat js,b).
  Proof.
    unfold BranchTable.targets. revert a. induction js as [|j js IH];intro a;[split;intro E;inversion E;reflexivity|].
    cbn [length map]. cbn [many]. rewrite !then_read.
    split;intros [v [t [E Q]]];apply then_read in Q as [xs [c [L K]]];inversion K;subst.
    - exists (N.of_nat j),t. split;[now apply idx_spec|]. apply then_read. exists (map N.of_nat js),b.
      split;[now apply IH|reflexivity].
    - exists j,t. split;[now apply idx_spec|]. apply then_read. exists js,b.
      split;[now apply IH|reflexivity].
  Qed.
  Lemma split_targets js d a b :
    many (length (js++[d])) idx a=Some (js++[d],b) <->
    exists c,many (length js) idx a=Some (js,c) /\ idx c=Some (d,b).
  Proof.
    split.
    - revert a. induction js as [|j js IH];intros a E.
      + apply then_read in E as [x [c [G Y]]]. inversion Y;subst. now exists a.
      + apply then_read in E as [x [c [G V]]]. apply then_read in V as [xs [v [F0 R]]].
        inversion R;subst. destruct (IH _ F0) as [u [L K]]. exists u. split;[|exact K].
        apply then_read. exists j,c. split;[exact G|]. apply then_read. now exists js,u.
    - intros [c [E K]]. rewrite app_length. eapply many_app;[exact E|].
      apply then_read. exists d,b. now split.
  Qed.
  Lemma table_spec a b c op :
    byte a=Some (14,b) ->
    (table b=Some (op,c) <->
    exists js d,Z0.table a js d c /\ op=BI_br_table js d).
  Proof.
    intro X. unfold table. rewrite then_read. split.
    - intros [js [t [Y H]]]. apply then_read in H as [d [v [K R]]]. inversion R;subst.
      apply vector_spec in Y as [u [E V]]. exists js,d. split;[|reflexivity].
      exists b,u. split;[exact X|]. split;[exact E|]. apply targets,split_targets. now exists t.
    - intros [js [d [[v [u [Y [L K]]]] ->]]]. unfold Z0.marker in Y. rewrite X in Y. injection Y as <-.
      apply targets,split_targets in K as [t [E V]]. exists js,t. split.
      + apply vector_spec. now exists u.
      + apply then_read. now exists d,c.
  Qed.

  Lemma indirect_spec a b c op :
    byte a=Some (17,b) ->
    (indirect b=Some (op,c) <->
      exists j,Z0.indirect a j c /\ op=BI_call_indirect j).
  Proof.
    intro X. unfold indirect. rewrite then_read. split.
    - intros [j [t [Y H]]]. apply then_read in H as [[] [v [K R]]]. inversion R;subst.
      exists j. split;[|reflexivity]. exists b,t. split;[exact X|].
      split;[now apply idx_spec|now apply exact_byte].
    - intros [j [[v [t [Y [L K]]]] ->]]. unfold Z0.marker in Y. rewrite X in Y. injection Y as <-.
      exists j,t. split;[now apply idx_spec|]. apply then_read. exists tt,c.
      split;[now apply exact_byte|reflexivity].
  Qed.
  Lemma sound a op c : parse a=Some (op,c) -> Z0.flat a op c.
  Proof.
    intro E. apply then_read in E as [x [b [X Y]]]. unfold tail in Y.
    destruct (N.eqb_spec x 12);[subst x|].
    { apply target_spec in Y as [j [K ->]]. apply Z0.jump. now exists b. }
    destruct (N.eqb_spec x 13);[subst x|].
    { apply target_spec in Y as [j [K ->]]. apply Z0.conditional. now exists b. }
    destruct (N.eqb_spec x 14);[subst x|].
    { apply (table_spec _ _ _ _ X) in Y as [js [d [K ->]]]. now apply Z0.switch. }
    destruct (N.eqb_spec x 15);[subst x|].
    { inversion Y;subst. now apply Z0.ret. }
    destruct (N.eqb_spec x 16);[subst x|].
    { apply target_spec in Y as [j [K ->]]. apply Z0.direct. now exists b. }
    destruct (N.eqb_spec x 17);[subst x|].
    { apply (indirect_spec _ _ _ _ X) in Y as [j [K ->]]. now apply Z0.lookup. }
    apply Z0.basic. apply then_read. now exists x,b.
  Qed.
  Lemma complete a op c : Z0.flat a op c -> parse a=Some (op,c).
  Proof.
    intro Z. unfold parse. rewrite then_read. destruct Z.
    - apply then_read in H as [x [z [E Y]]]. exists x,z. split;[exact E|].
      unfold tail. repeat match goal with |- context [if x=? ?k then _ else _]=>destruct (N.eqb_spec x k) as [->|];[discriminate|] end. exact Y.
    - destruct H as [u [E K]]. exists 12,u. split;[exact E|]. apply target_spec. now exists j.
    - destruct H as [u [E K]]. exists 13,u. split;[exact E|]. apply target_spec. now exists j.
    - pose proof H as [z [_ [E _]]]. exists 14,z. split;[exact E|].
      apply (table_spec _ _ _ _ E). now exists js,d.
    - exists 15,b. now split.
    - destruct H as [u [E K]]. exists 16,u. split;[exact E|]. apply target_spec. now exists j.
    - pose proof H as [z [_ [E _]]]. exists 17,z. split;[exact E|].
      apply (indirect_spec _ _ _ _ E). now exists j.
  Qed.

  Lemma primitive f : advances (Primitive.fields f).
  Proof.
    destruct f;cbn [Primitive.fields];unfold Primitive.variable,Primitive.memory,Primitive.reserved;
      repeat first [apply ret_ok|apply unsigned|apply expect_ok|apply leb_ok|apply check_ok|
        apply many_ok|apply byte_ok|apply bind_ok|match goal with |- forall _, advances _ => intro end].
  Qed.
  Lemma fields x : advances (tail x).
  Proof.
    unfold tail. repeat match goal with |- context [if ?k then _ else _]=>destruct k end.
    all: try (unfold target;apply bind_ok;[apply idx_ok|intro;apply ret_ok]).
    - apply bind_ok;[apply vector_ok,idx_ok|]. intro js. apply bind_ok;[apply idx_ok|intros;apply ret_ok].
    - apply ret_ok.
    - apply bind_ok;[apply idx_ok|]. intro j. apply bind_ok;[apply expect_ok|intros;apply ret_ok].
    - destruct (Primitive.identify x);[apply primitive|apply fail_ok].
  Qed.
  Lemma progress a op c : parse a=Some (op,c) -> spans a c /\ pc a<pc c.
  Proof.
    intro E. apply then_read in E as [x [b [X Y]]].
    destruct (octet _ _ _ X) as [V [L U]]. pose proof (fields _ _ _ _ Y) as G.
    split;[exact (compose _ _ _ V G)|pose proof (sizes _ _ G);lia].
  Qed.
  Lemma excludes x b op c : tail x b=Some (op,c) ->
    x<>2 /\ x<>3 /\ x<>4 /\ x<>5 /\ x<>11.
  Proof. intros E. repeat split;intro H;subst x;discriminate. Qed.
End FlatCode.
