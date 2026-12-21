(* SPDX-License-Identifier: Apache-2.0 *)
(* A chain of suspended callers. Each one owns exactly the values
   below its callee's FP and control records below the saved BP. *)
From WAFER Require Export Within Unwind Launch.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine Retire World.
Import WAFER.Display.Display.
Module Trail.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module H:=History.
  Module Q:=Focus.
  Module W:=Within.
  Module P:=StackPut.
  Module U:=ReturnClock.
  Record caller:=Saved {bank:file; site:Q.point}.
  Definition saved_pc (c:file) r:= Records.frame (c PC) (c FP) (B.result r) (c BP).
  Fixpoint chain p m fp bp r (cs:list caller) :=
    match cs with
    | []=>fp=0 /\ bp=1 /\ Snapshot.get m 3 0=Some (Records.frame 0 0 (B.result r) 0)
    | Saved c x::tail=>
       Q.waiting p m c x r /\
       fp=W.bound c x /\ bp=c CP+1 /\
       Snapshot.get m 3 (c CP)=Some (saved_pc c r) /\
       chain p m (c FP) (c BP) (Q.returns x) tail
    end.
  Definition agrees p m (s:file) r cs := chain p m (s FP) (s BP) r cs.
  Fixpoint plug cs expr :=
    match cs with []=>expr | Saved _ x::tail=>plug tail (Q.insert x expr) end.
  Fixpoint root r cs :=
    match cs with []=>r | Saved _ x::tail=>root (Q.returns x) tail end.
  Lemma bounds p m c x r : Q.waiting p m c x r ->
    0 < c BP /\ c BP<=c CP /\ c FP<=Q.height c x /\ Q.height c x<=W.bound c x.
  Proof.
    intros [[_ _ _ [_ B0 D _ _]] _].
    unfold W.bound,Q.height,H.base,anchor. lia.
  Qed.
  Lemma retain m out p c x r :
    Q.waiting p m c x r ->
    (forall j,j < c CP -> Snapshot.get out 3 j=Snapshot.get m 3 j) ->
    (forall j,j<W.bound c x -> Snapshot.get out 2 j=Snapshot.get m 2 j) ->
    Q.waiting p out c x r.
  Proof.
    intro K. pose proof (bounds _ _ _ _ _ K) as [_ [_ [_ Y]]].
    intros G V. destruct K as [D [T0 W0]]. split.
    - apply (Q.saved _ _ _ _ _ _ _ D eq_refl eq_refl eq_refl G). intros. apply V;lia.
    - split;[|exact W0]. apply (H.stack_agree _ _ _ _ T0). intros. now apply V.
  Qed.
  Lemma move p m out (s t:file) r cs :
    agrees p m s r cs -> Q.lower m out s -> t FP=s FP -> t BP=s BP ->
    agrees p out t r cs.
  Proof.
    unfold agrees. intros C [G V] F D. rewrite F,D. clear t F D.
    revert r s C G V. induction cs as [|[c x] cs IH];intros r s C G V.
    - destruct C as [X [Y Z0]]. cbn [chain]. rewrite G by lia. auto.
    - destruct C as [K [X [Y [Z0 L]]]].
      pose proof (bounds _ _ _ _ _ K) as [B0 [C [M N]]]. cbn [chain].
      split.
      + apply (retain _ _ _ _ _ _ K);intros;[apply G|apply V];lia.
      + split;[exact X|]. split;[exact Y|]. split;[now rewrite G by lia|].
        eapply IH;[exact L| |];intros;[apply G|apply V];lia.
  Qed.
  Lemma fresh p m (s:file) r :
    s FP=0 -> s BP=1 -> U.linked m s PhysicalState.empty (B.result r) ->
    agrees p m s r [].
  Proof. intros X Y [_ [_ E]]. exact (conj X (conj Y E)). Qed.
  Lemma nil p m s r : agrees p m s r [] ->
    s FP=0 /\ U.linked m s PhysicalState.empty (B.result r).
  Proof.
    intros [X [Y Z0]]. split;[exact X|]. split;[exact (proj1 (proj1 Launch.cold))|]. now split.
  Qed.
  Lemma push p m out s c t x r cs :
    Q.waiting p m c x r -> agrees p m s (Q.returns x) cs ->
    Pop.context s c ->
    t FP=W.bound c x -> t BP=c CP+1 ->
    Snapshot.get out 3 (c CP)=Some (saved_pc c r) ->
    (forall j,j < c CP -> Snapshot.get out 3 j=Snapshot.get m 3 j) ->
    (forall j,j<W.bound c x -> Snapshot.get out 2 j=Snapshot.get m 2 j) ->
    agrees p out t r (Saved c x::cs).
  Proof.
    intros A K [_ [F [B0 _]]] Y V E D L.
    pose proof (bounds _ _ _ _ _ A) as [P0 [C [M N]]].
    split;[exact (retain _ _ _ _ _ _ A D L)|]. split;[exact Y|]. split;[exact V|].
    split;[exact E|]. refine (move _ _ _ _ _ _ _ K _ F B0). split;intros;[apply D|apply L];lia.
  Qed.
  Lemma pop p m out s c t x r cs :
    agrees p m s r (Saved c x::cs) -> U.restored s c t ->
    Operands.intact m out (s FP) ->
    agrees p out t (Q.returns x) cs.
  Proof.
    intros [A [X [_ [_ K]]]] [_ F B0 _ _] I.
    pose proof (bounds _ _ _ _ _ A) as [_ [_ [M N]]].
    refine (move _ _ _ _ _ _ _ K _ F B0). split;intros;apply I;lia.
  Qed.

  Lemma caller_link p m s c x r cs : agrees p m s r (Saved c x::cs) ->
    U.linked m s c (B.result r) /\ c CP<>0.
  Proof.
    intros [A [_ [Y [E _]]]]. pose proof (bounds _ _ _ _ _ A) as [B0 [C _]].
    split;[|lia]. split;[exact (proj2 (proj2 (proj2 A)))|]. now split.
  Qed.
  Section Semantics.
    Context {hf:eqtype.Equality.type} (h:host hf)
      (hs:eqtype.Equality.sort (host_state h)).
    Local Notation plus := (Flow.plus h hs).
    Local Notation many := (Flow.many h hs).
    Lemma insert x st expr st' ys :
      W.reduction h hs st expr st' ys ->
      W.reduction h hs st (Q.insert x expr) st' (Q.insert x ys).
    Proof. intros R outer. apply Enclose.frame,Flow.extend,R. Qed.
    Lemma lift cs st expr st' ys :
      W.reduction h hs st expr st' ys ->
      W.reduction h hs st (plug cs expr) st' (plug cs ys).
    Proof.
      revert expr ys. induction cs as [|[c x] cs IH];intros expr ys R;[exact R|].
      apply IH. now apply insert.
    Qed.
    Lemma maybe cs st expr st' ys :
      (forall caller,many st caller expr st' caller ys) ->
      forall caller,many st caller (plug cs expr) st' caller (plug cs ys).
    Proof.
      revert expr ys. induction cs as [|[c x] cs IH];intros expr ys R;[exact R|].
      apply IH. intro outer. apply Enclose.maybe. destruct (R (Q.fn x)) as [[-> [_ ->]]|V].
      - left. now repeat split.
      - right. now apply Flow.extend.
    Qed.
    Lemma propagate x st :
      W.reduction h hs st (Q.insert x [AI_trap]) st [AI_trap].
    Proof.
      intro outer. unfold Q.insert.
      destruct (Flow.drop_trap h hs st (Q.fn x) (Q.stack x) (to_e_list (Q.body x)))
        as [[_ [_ E]]|R];[rewrite E|now apply Enclose.fault].
      eapply Flow.join;[apply Flow.local|apply Flow.trapped_local].
      eapply Flow.before;[|apply Flow.trapped_label].
      destruct (Enclose.unwind h hs st (Q.fn x) (Q.scopes x)) as [[_ [_ E0]]|Q0].
      - unfold inside. rewrite E0. left. now repeat split.
      - right. now apply Flow.label.
    Qed.
    Lemma trap cs st expr : W.reduction h hs st expr st [AI_trap] ->
      W.reduction h hs st (plug cs expr) st [AI_trap].
    Proof.
      revert expr. induction cs as [|[c x] cs IH];intros expr R;[exact R|].
      apply IH. intro outer. eapply Flow.join;[apply insert;exact R|apply propagate].
    Qed.
  End Semantics.
End Trail.
