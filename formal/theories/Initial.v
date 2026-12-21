(* SPDX-License-Identifier: Apache-2.0 *)
(* Begin an exported native invocation directly from the reset image. *)
From WAFER Require Export Execution.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine Retire World.
Import WAFER.Display.Display.
Module Initial.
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
  Definition begin_at args addr:=v_to_e_list args++[AI_invoke addr].
  Lemma limits m c n top :
    Launch.bounds m n top -> Launch.loaded c n top -> sync c m.
  Proof.
    intros [L [U T0]] [X Y]. unfold sync,Snapshot.pages,Snapshot.limit,Snapshot.page_info,Snapshot.data.
    rewrite X,Y,T0. unfold clip,Records.pair. split.
    - change (n=(top*2^32+n) mod 2^32). apply N.mod_unique with top;lia.
    - apply N.div_unique with n;lia.
  Qed.
  Record ready {hf:eqtype.Equality.type} imports p (st:store_record (eqtype.Equality.sort hf)) m args addr r : Prop := {
    dictionary:@D.prepared hf imports p st;
    heap:objects p st m;
    inputs:NativeCall.arguments m 0 args;
    invocation:exists idx count n top ts es,
      Launch.header m idx count n top /\
      nth_error (inst_funcs (inst p)) (N.to_nat idx)=Some addr /\
      nth_error (s_funcs st) addr=Some (FC_func_native (inst p) (Tf (map typeof args) (sigs r)) ts es)
  }.
  Section Semantics.
    Context {hf:eqtype.Equality.type} (h:host hf)
      (hs:eqtype.Equality.sort (host_state h)).
    Local Notation plus := (Flow.plus h hs).
    Local Notation many := (Flow.many h hs).
    Theorem start imports p st m args addr r :
      @ready hf imports p st m args addr r ->
      R.step h hs imports p r st m PhysicalState.empty (begin_at args addr) 0.
    Proof.
      intros [E O V [idx [count [n [top [ts [es [L [J K]]]]]]]]].
      destruct (Launch.entry (rom p) (mut p) _ _ _ _ _ L)
        as [c [T0 [H0 [S0 [I0 [[Cp [Bp [Fp [Sp Pc]]]] A]]]]]].
      destruct (D.lookup _ _ _ E idx addr (map typeof args) r _
        (Launch.low _ _ _ _ _ L) J K eq_refl) as [us body d a z Y U|fn d X Y];[|congruence].
      rewrite <-I0 in U.
      assert (G:F.height c d=0+H.len args).
      { unfold F.height. rewrite Cp,N.eqb_refl,(D.args _ _ _ _ _ _ _ _ _ U). unfold H.len.
        now rewrite map_length,N.add_0_l. }
      destruct (Enter.enter _ st m c args r us body d a z 0 O
        (limits _ _ _ _ (Launch.limit _ _ _ _ _ L) A) H0 S0 U G V) as [j [out [t [N [Bad|Good]]]]].
      - destruct (R.rejection _ _ _ _ _ _ _ _ T0 Bad) as [R0 [Z0 W0]].
        eapply R.halt;[exact R0|exact (objects_scratch _ _ _ _ O W0)|right;right;now split|].
        intro outer. left. repeat split.
      - destruct Good as [T1 X XF XB M _ _].
        eapply (R.move h hs imports p r st _ _ _ _ st out t (D.start p args us r body a z) [] (29+j));
          [lia|exact (join _ _ _ _ _ _ _ _ _ _ T0 T1)| |].
        + constructor;[exact E|exact X| |reflexivity].
          unfold C.agrees. cbn [C.chain Q.returns D.start]. unfold C.saved_pc in M.
          rewrite Cp,Fp,Bp,Pc in M. rewrite Cp in XB. now repeat split.
        + left. exact (D.invoke h hs st p args us r body a z addr Y).
    Qed.
  End Semantics.
End Initial.
