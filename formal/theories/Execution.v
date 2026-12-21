(* SPDX-License-Identifier: Apache-2.0 *)
(* One boundary of a linked instance, under any stack of callers. *)
From WAFER Require Export Leave Invoke.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine Retire World.
Import WAFER.Display.Display.
Module Execution.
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
  Section Semantics.
    Context {hf:eqtype.Equality.type} (h:host hf)
      (hs:eqtype.Equality.sort (host_state h)).
    Local Notation plus := (Flow.plus h hs).
    Local Notation many := (Flow.many h hs).
    Theorem progress imports p root st m s x cs :
       @R.invariant hf imports p root st m s x cs ->
       R.step h hs imports p root st m s (R.view x cs) (Q.rank x).
    Proof.
      intros [E U A B0]. pose proof U as [O [J K]].
      destruct (Activation.progress h hs _ _ _ _ _ (D.linked _ _ _ E) U)
         as [st' out t y n Adv Y N T0 Run Fn Fp Bp Low | n status G N V T0 |n Full N T0
         |n u b base v garbage G V N Fp Pc T0 |n c y args addr result G Y N V M].
      - eapply (R.move h hs imports p root st m s _ _ st' out t y cs n);[exact N|exact T0| |].
        + constructor;[exact (D.valid _ _ _ _ E Fn)|exact Run|rewrite Y;exact (C.move _ _ _ _ _ _ _ A Low Fp Bp)|now rewrite Y].
        + destruct Adv as [G|[L G]];[left;now apply C.lift|right;split;[exact L|now apply C.maybe]].
      - eapply (R.halt h hs imports p root st m s _ _ (n+1) m status [AI_trap]);
          [exact (Unwind.reported _ _ _ _ _ _ T0 ltac:(lia))|exact O|right;left;now split|].
        intro outer. right. exact (C.trap h hs cs st _ G outer).
      - eapply (R.halt h hs imports p root st m s _ _ (n+1) m 9 (R.view x cs));
          [exact (Unwind.reported _ _ _ _ _ _ T0 ltac:(lia))|exact O| |].
        + right. right. split;[reflexivity|]. exists 0%nat,s,m.
          split;[lia|]. split;[apply R.zero|unfold Enter.full;tauto].
        + intro outer. left. repeat split.
      - exact (Leave.finish h hs imports p root st m s (Q.returns x) cs (Q.term x) (Q.rank x) n u b base v garbage E O J A B0 G V N Fp Pc T0).
      - eapply (Invoke.enter h hs imports p root st m s cs (Q.term x) (Q.rank x) n c y args addr result);
          [exact E|exact O|exact J|now rewrite Y|now rewrite Y|exact G|exact N|exact V|exact M].
    Qed.
  End Semantics.
End Execution.
