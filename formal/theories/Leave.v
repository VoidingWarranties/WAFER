(* SPDX-License-Identifier: Apache-2.0 *)
(* One proof for explicit return, natural function end and branches
   to the implicit label. The root returns through value slot zero. *)
From Sable Require Export Runtime.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine Retire World.
Import Sable.Display.Display.
Module Leave.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module H:=History.
  Module Q:=Focus.
  Module W:=Within.
  Module P:=StackPut.
  Module C:=Trail.
  Module D:=Procedures.
  Module F:=FrameClock.
  Module R:=Runtime.
  Lemma arity v r : S.types (T.vals v)=sigs r -> T.has v=B.result r.
  Proof. destruct v,r;try reflexivity;discriminate. Qed.
  Section Semantics.
    Context {hf:eqtype.Equality.type} (h:host hf)
      (hs:eqtype.Equality.sort (host_state h)).
    Local Notation plus := (Flow.plus h hs).
    Local Notation many := (Flow.many h hs).
    Theorem finish imports p root st m s r cs expr k n u b base v garbage :
      @D.prepared hf imports p st -> objects p st m -> sync s m ->
      C.agrees p m s r cs -> C.root r cs=root ->
      W.reduction h hs st expr st (Flow.stack (T.vals v)) ->
      S.types (T.vals v)=sigs r -> (0<n)%nat -> s FP<=base -> Reader.pc b<>0 ->
      P.pending (rom p) (mut p) m s base (T.vals v++garbage) n u b Return ->
      R.step h hs imports p root st m s (C.plug cs expr) k.
    Proof.
      intros E O J A <- G X N L Z0 U.
      pose proof (arity _ _ X) as Ar. destruct cs as [|[c x] cs].
      - destruct (C.nil _ _ _ _ A) as [F0 K]. rewrite <-Ar in K.
        pose proof (Unwind.exit_call _ _ _ _ _ v garbage _ _ _ _ U Z0 F0 K eq_refl) as T0.
        eapply (R.halt h hs _ _ _ _ _ _ _ _ _ (Unwind.deliver m v) 0 (Flow.stack (T.vals v))).
        + exact T0.
        + exact (objects_scratch _ _ _ _ O (proj1 (Jump.keep m 0 v))).
        + left. split;[reflexivity|]. exists v. split;[exact X|]. split;[reflexivity|apply Unwind.result].
        + intro outer. right. apply G.
      - destruct (C.caller_link _ _ _ _ _ _ _ A) as [K V]. rewrite <-Ar in K.
        pose proof A as [Wait [Fp [Bp _]]].
        pose proof Wait as [_ [Take [Pc _]]].
        change (Operands.stack m (W.bound c x) (Q.stack x)) in Take.
        destruct (Unwind.resume _ _ _ _ _ v garbage _ _ _ c (Q.pc x) (Q.height c x) (Q.stack x)
           U Z0 L K V Pc Fp ltac:(now rewrite Fp)) as [t [T0 [At [Restore I]]]].
        pose proof (C.pop _ _ _ _ _ _ _ _ _ A Restore I) as Rest.
        destruct Restore as [Cp Fp' Bp' Pc' [Pg Max]].
        pose proof (proj1 (Jump.keep m (s FP) v)) as Scratch.
        eapply (R.move h hs _ _ _ _ _ _ _ _ st _ t (Q.resume x (T.vals v)) cs);
          [|exact T0| |].
        + lia.
        + constructor;[exact E| |exact Rest|reflexivity].
          split;[exact (objects_scratch _ _ _ _ O Scratch)|].
          split;[exact (Q.limits _ _ _ _ J Pg Max Scratch)|].
          apply (Q.waited _ _ _ _ _ _ _ _ Wait X Fp' Bp' Cp);[| |exact At].
          * intros. apply I;lia.
          * unfold W.bound in Fp. intros. apply I;lia.
        + left. unfold R.view. rewrite Q.inserted. cbn [C.plug].
          now apply C.lift,C.insert.
    Qed.
  End Semantics.
End Leave.
