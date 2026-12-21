(* SPDX-License-Identifier: Apache-2.0 *)
(* Restoring operands and PCs for arbitrary branch depths. Dropped
   labels leave unreachable records above CP. No reads depend on them. *)
From WAFER Require Export Within.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine Retire World.
Import Display.
Module Jump.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module H:=History.
  Module Q:=Focus.
  Module W:=Within.
  Module P:=StackPut.
  Module J:=BranchJump.
  Lemma skip p f r z first last :
    well p f r z (first++last) -> well p f r z last.
  Proof. induction first;[trivial|intro W0;apply IHfirst;exact (proj2 W0)]. Qed.
  Lemma target_index m s f first l ls :
    H.stored m s f (first++l::ls) ->
    H.len first<J.depth s /\ J.slot s (H.len first)=s BP+H.len ls.
  Proof.
    intro Y. pose proof (H.depth _ _ _ _ Y) as D. rewrite H.len_app,H.cons in D.
    unfold J.depth,J.slot. lia.
  Qed.
  Lemma keep m h v :
    scratch m (T.save m h v) /\
    (forall j,Snapshot.get (T.save m h v) 3 j=Snapshot.get m 3 j) /\
    (forall j,j<h -> Snapshot.get (T.save m h v) 2 j=Snapshot.get m 2 j).
  Proof.
    destruct v as [v|];cbn [T.save].
    - split;[apply scratch_write;now left|]. split;[reflexivity|].
      intros j L. apply Snapshot.distinct. lia.
    - split;[apply scratch_refl|]. now split.
  Qed.
  Lemma extend rom mut m s f first l ls vs n u b :
    H.stored m s f (first++l::ls) ->
    P.pending rom mut m s (H.base s f (first++l::ls)) vs n u b Branch ->
    P.pending rom mut m s (H.base s f ls) (vs++H.outer first++saved l) n u b Branch.
  Proof.
    change (first++l::ls) with (first++[l]++ls). rewrite app_assoc.
    intros A Y. pose proof (H.expand _ _ _ _ _ _ _ _ _ _ _ _ A Y) as E.
    rewrite H.outer_app in E. cbn [H.outer] in E. now rewrite app_nil_r in E.
  Qed.
  Definition source f r first l ls v garbage es :=
    activation f r (first++l::ls) (Flow.code (T.vals v++garbage) (BI_br (length first)::es)).
  Section Semantics.
    Context {hf:eqtype.Equality.type} (h:host hf)
      (hs:eqtype.Equality.sort (host_state h)).
    Local Notation plus := (Flow.plus h hs).
    Local Notation many := (Flow.many h hs).
    Lemma leave p st m s f r z first l ls v garbage es n u b k :
      objects p st m -> sync s m -> f_inst f=inst p ->
      well p f r z (first++l::ls) -> H.stored m s f (first++l::ls) ->
      P.pending (rom p) (mut p) m s (H.base s f (first++l::ls)) (T.vals v++garbage) n u b Branch ->
      u Aux=H.len first -> repeat_at l=None ->
      T.has v=B.result (target l) -> S.types (T.vals v)=sigs (target l) ->
      W.action h hs p st m s r (source f r first l ls v garbage es) k.
    Proof.
      intros A U F K L E X R V Y.
      destruct (skip _ _ _ _ _ _ K) as [D G].
      pose proof (destination _ _ _ _ _ _ D) as Z0.
      destruct (target_index _ _ _ _ _ _ L) as [I C].
      assert (Loop:looping l=false) by (unfold looping;now rewrite R).
      assert (Dest:dest l=next l) by (unfold dest;now rewrite R).
      pose proof (H.head _ _ _ _ _ _ L) as M.
      unfold H.entry in M. rewrite H.base_cons,<-V,Loop,Dest in M.
      rewrite Dest in Z0.
      pose proof (extend _ _ _ _ _ _ _ _ _ _ _ _ L E) as P0.
      replace ((T.vals v++garbage)++H.outer first++saved l) with
        (T.vals v++(garbage++H.outer first)++saved l) in P0 by now rewrite <-!app_assoc.
      destruct (T.jump _ _ _ _ _ v (garbage++H.outer first) (saved l) _ _ _ _ false _
        P0 (H.floor _ _ _ _ L) I X Z0 M) as [t [Q0 [At [Cp O]]]].
      destruct (keep m (H.base s f ls+H.len (saved l)) v) as [Sc [Ct Va]].
      eapply (W.advance h hs _ _ _ _ _ _ _ f z ls (T.vals v++saved l) (next l) (tail l));
        [| |exact Q0|exact A|exact U|exact F|exact G| | |exact At|exact O|exact Sc|].
      - intro outer. unfold source,activation,inside. rewrite plug_app. cbn [plug].
        apply Flow.local,Flow.label,Enclose.labels.
        exact (Enclose.branch h hs st f l first v garbage es R V).
      - lia.
      - unfold target in Y. rewrite Loop in Y. rewrite S.app,Y. exact (proj1 D).
      - destruct O as [Fp [Bp _]].
        change (first++l::ls) with (first++[l]++ls) in L. rewrite app_assoc in L.
        apply (H.restore _ _ _ _ _ _ _ L Fp Bp);[change (flag false) with 0 in Cp;lia|auto|].
        intros. apply Va;lia.
      - split;[auto|]. unfold H.base,anchor in Va. intros. apply Va;lia.
    Qed.

    Lemma restart p st m s f r z first l ls a body garbage es n u b k :
      objects p st m -> sync s m -> f_inst f=inst p ->
      well p f r z (first++l::ls) -> H.stored m s f (first++l::ls) ->
      P.pending (rom p) (mut p) m s (H.base s f (first++l::ls)) garbage n u b Branch ->
      u Aux=H.len first -> repeat_at l=Some (a,body) ->
      W.action h hs p st m s r (source f r first l ls None garbage es) k.
    Proof.
      intros A U F K L E X R. pose proof (skip _ _ _ _ _ _ K) as G.
      pose proof (destination _ _ _ _ _ _ (proj1 G)) as Z0.
      destruct (target_index _ _ _ _ _ _ L) as [I C].
      assert (Loop:looping l=true) by (unfold looping;now rewrite R).
      assert (Dest:dest l=a) by (unfold dest;now rewrite R).
      pose proof (H.head _ _ _ _ _ _ L) as M.
      unfold H.entry,target in M. rewrite Loop,Dest in M. rewrite Dest in Z0.
      pose proof (H.expand _ _ _ _ _ _ _ _ _ _ _ _ L E) as P0.
      assert (D:P.pending (rom p) (mut p) m s (H.base s f (l::ls))
        (T.vals None++(garbage++H.outer first)++[]) n u b Branch) by now rewrite app_nil_r.
      destruct (T.jump _ _ _ _ _ None (garbage++H.outer first) [] _ _ _ _ true _
        D (H.floor _ _ _ _ L) I X Z0 ltac:(rewrite N.add_0_r;exact M)) as [t [Q0 [At [Cp O]]]].
      eapply (W.advance h hs _ _ _ _ _ _ _ f z (l::ls) [] a body);
        [| |exact Q0|exact A|exact U|exact F|exact G| | |exact At|exact O|apply scratch_refl|apply Q.reflexive].
      - intro outer. unfold source,activation,inside. rewrite plug_app. cbn [plug].
        apply Flow.local,Flow.label,Enclose.labels.
        exact (Enclose.restart h hs st f l a body first garbage es R).
      - lia.
      - destruct G as [[_ B0] _]. rewrite R in B0. exact (proj2 B0).
      - destruct O as [Fp [Bp _]]. apply (H.restore _ _ _ _ _ _ _ L Fp Bp);
          [change (flag true) with 1 in Cp;rewrite H.cons;lia|reflexivity|reflexivity].
    Qed.
  End Semantics.
End Jump.
