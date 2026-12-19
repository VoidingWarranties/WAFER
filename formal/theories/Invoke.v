(* SPDX-License-Identifier: Apache-2.0 *)
(* Resolve typed requests using the prepared dictionary, push an
   activation, or produce a host service boundary. *)
From Sable Require Export Runtime.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine Retire World.
Import Sable.Display.Display.
Module Invoke.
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
    Theorem enter imports p root st m s cs expr k n c x args addr r :
      @D.prepared hf imports p st -> objects p st m -> sync s m ->
      C.agrees p m s (Q.returns x) cs -> C.root (Q.returns x) cs=root ->
      W.reduction h hs st expr st (W.invoke x args addr) ->
      (0<n)%nat -> W.request p m s n c x args r ->
      @W.resolves hf p st c addr args r ->
      R.step h hs imports p root st m s (C.plug cs expr) k.
    Proof.
      intros E O J A B0 G N V M.
      destruct (D.address _ _ _ _ _ _ _ _ _ _ _ E V M)
        as [ts es d a z Y U|fn d I Y D0 L0 R0 P0 Z0].
      - pose proof V as [[T0 H0 S0 Live K _ _ _] Wait].
        destruct (Enter.request _ _ _ _ _ _ _ _ d V) as [Height Args].
        assert (J0:sync c m).
        { destruct K as [_ [_ [_ [Pg Max]]]]. unfold sync. now rewrite Pg,Max. }
        destruct (Enter.enter _ _ _ _ _ _ _ _ _ _ _ _ O J0 H0 S0 U Height Args)
          as [j [out [t [L [Bad|Good]]]]].
        + destruct (R.rejection _ _ _ _ _ _ _ _ T0 Bad) as [Q0 [Cap Sc]].
          eapply (R.halt h hs imports p root st m s _ k _ out 9 (C.plug cs expr));
            [exact Q0|exact (objects_scratch _ _ _ _ O Sc)| |].
          * right. right. now split.
          * intro outer. left. now repeat split.
        + pose proof (Enter.continued _ _ _ _ _ _ _ _ _ _ _ Good _ _ _ Wait eq_refl A K) as Chain.
          destruct Good as [Q0 Run _ _ _ _ _].
          eapply (R.move _ _ _ _ _ _ _ _ _ _ st out t (D.start p args ts r es a z)
            (C.Saved c x::cs));[|exact (join _ _ _ _ _ _ _ _ _ _ T0 Q0)| |].
          * lia.
          * constructor;[exact E|exact Run|exact Chain|exact B0].
          * left. unfold R.view. cbn [C.plug]. apply C.lift. intro outer.
            eapply Flow.join;[apply G|]. apply C.insert.
            exact (D.invoke h hs st p args ts r es a z addr Y).
      - eapply (R.host_call _ _ _ _ _ _ _ _ _ _ n c x cs args addr r d fn);
          [exact I|exact N|]. constructor;try assumption. now apply C.lift.
    Qed.
  End Semantics.
End Invoke.
