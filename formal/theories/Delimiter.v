(* SPDX-License-Identifier: Apache-2.0 *)
(* Popping a label joins its suspended operand segment. A then arm
   ending at else uses the saved PC, and a function end takes Return. *)
From Sable Require Export Within.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine Retire World.
Import Display.
Module Delimiter.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module H:=History.
  Module Q:=Focus.
  Module W:=Within.
  Module P:=StackPut.
  Module C:=CloseLabel.
  Lemma combine p m s f l ls a vs :
    H.stored m s f (l::ls) ->
    at_pc (rom p) m s a (H.base s f (l::ls)) vs ->
    at_pc (rom p) m s a (H.base s f ls) (vs++saved l).
  Proof.
    intros L [R X Y]. rewrite H.base_cons in X. constructor;[exact R| |].
    - rewrite app_length,Nat2N.inj_add. unfold H.len in *. lia.
    - rewrite X. apply H.stack. split;[now rewrite X in Y|].
      rewrite <-H.base_cons. exact (proj1 (proj2 (H.remove _ _ _ _ _ L))).
  Qed.
  Lemma resume p m s f r z l ls vs :
    condition p f r z ls l -> H.stored m s f (l::ls) ->
    at_pc (rom p) m s (ending l) (H.base s f (l::ls)) vs ->
    exists n,(0<n)%nat /\ C.resumed (rom p) (mut p) m s (H.base s f ls) (vs++saved l) n (next l).
  Proof.
    intros A L R. pose proof (combine _ _ _ _ _ _ _ _ L R) as E.
    pose proof (H.depth _ _ _ _ L) as D. rewrite H.cons in D.
    pose proof (H.floor _ _ _ _ L) as F.
    destruct A as [[U Y] K].
    assert (Z:Z.marker (ending l) 11 (next l) \/
        (repeat_at l=None /\ exists b,Z.marker (ending l) 5 b)).
    { destruct (repeat_at l) as [[a es]|];tauto. }
    destruct Z as [X|[J [b X]]].
    - exists 15%nat. split;[lia|]. apply (C.end_block _ _ _ _ _ _ _ _ E X);lia.
    - pose proof (proj1 (H.remove _ _ _ _ _ L)) as G.
      unfold H.entry,dest in G. rewrite J in G.
      pose proof (Z.start _ _ _ _ U) as V.
      assert (M:H.base s f (l::ls)<65536).
      { pose proof (VariableClock.bounded _ (proj1 (Prefix.live _ _ _ (position _ _ _ _ _ _ R)))).
        pose proof (height _ _ _ _ _ _ R). lia. }
      destruct (Records.labels _ _ (looping l) (B.result (target l)) (Records.address _ _ V) M)
        as [I [Pc _]].
      exists 29%nat. split;[lia|]. exact (C.else_arm _ _ _ _ _ _ _ _ _ _ E X ltac:(lia) G I Pc V).
  Qed.
  Section Semantics.
    Context {hf:eqtype.Equality.type} (h:host hf)
      (hs:eqtype.Equality.sort (host_state h)).
    Local Notation plus := (Flow.plus h hs).
    Local Notation many := (Flow.many h hs).
    Theorem progress p st m s f r z ls vs a :
      Q.running p st m s (Q.Point f r z ls vs a []) ->
      W.progress h hs p st m s (Q.Point f r z ls vs a []).
    Proof.
      intros [O [J [[F K [U Y] L] G]]].
      cbn [Q.fn Q.stop Q.returns Q.scopes Q.pc Q.body Q.stack] in *.
      unfold Q.height in G. cbn [Q.fn Q.scopes] in G.
      assert (a=closing z ls) by (inversion U;reflexivity). subst a.
      apply S.tail in Y. destruct ls as [|l ls].
      - destruct K as [b X]. destruct (exact_values _ _ Y) as [v [-> R]].
        assert (Cp:s CP=s BP) by
          (rewrite (H.depth _ _ _ _ L);change (s BP+0=s BP);lia).
        destruct (C.returning _ (mut p) _ _ _ _ _ _ _ G X (or_intror (conj eq_refl Cp))) as [u D].
        eapply (W.finish _ _ _ _ _ _ _ _ _ 15 u b (H.base s f []) v []);
          [intro outer;exact (Enclose.function_end h hs st f r outer v R)|exact Y|lia|
            unfold H.base,anchor;lia|exact (Z.forward _ _ _ X)|now rewrite app_nil_r].
      - destruct K as [A0 K]. destruct (resume _ _ _ _ _ _ _ _ _ A0 L G)
          as [n [N [t [D [P0 [Cp C0]]]]]].
        eapply (W.advance _ _ _ _ _ _ _ _ _ f z ls (vs++saved l) (next l) (tail l) n t m);
          [|exact N|exact D|exact O|exact J|exact F|exact K| | |exact P0|exact C0|apply scratch_refl|apply Q.reflexive].
        + intro outer. exact (Enclose.frame h hs _ _ _ _ _ _ ls r outer (Enclose.end_label h hs st f l vs)).
        + rewrite S.app,Y. exact (proj1 A0).
        + destruct C0 as [Fp [Bp _]]. pose proof (H.depth _ _ _ _ L) as E. rewrite H.cons in E.
          apply (H.restore m m s t f [l] ls L Fp Bp);[lia|reflexivity|reflexivity].
    Qed.
  End Semantics.
End Delimiter.
