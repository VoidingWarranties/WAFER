(* SPDX-License-Identifier: Apache-2.0 *)
(* Total progress at an instruction boundary of a linked activation.
   No instruction, value, branch depth or fuel is chosen by a test. *)
From WAFER Require Export CallSite Opening Delimiter Depth.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine Retire World.
Import WAFER.Display.Display.
Module Activation.
  Local Open Scope N_scope.
  Module Q:=Focus.
  Module W:=Within.
  Section Semantics.
    Context {hf:eqtype.Equality.type} (h:host hf)
      (hs:eqtype.Equality.sort (host_state h)).
    Local Notation plus := (Flow.plus h hs).
    Local Notation many := (Flow.many h hs).
    Lemma flat p st m s f r z ls vs a op b es :
      @Links.linked hf p st -> Q.running p st m s (Q.Point f r z ls vs a (op::es)) ->
      Z.flat a op b -> Z.sequence p b es (closing z ls) ->
      W.progress h hs p st m s (Q.Point f r z ls vs a (op::es)).
    Proof.
      intros D K E. destruct E;intro U.
      - eapply W.primitive;eassumption.
      - eapply Depth.direct;eassumption.
      - eapply Depth.conditional;eassumption.
      - eapply Depth.table;eassumption.
      - eapply Depth.return_now;eassumption.
      - eapply CallSite.direct;eassumption.
      - eapply CallSite.indirect;eassumption.
    Qed.
    Theorem progress p st m s x :
      @Links.linked hf p st -> Q.running p st m s x -> W.progress h hs p st m s x.
    Proof.
      destruct x as [f r z ls vs a es]. intros D K.
      pose proof (proj1 (Q.future _ _ _ _ _ (proj1 (proj2 (proj2 K))))) as E.
      cbn [Q.pc Q.body Q.stop Q.scopes] in E.
      remember (closing z ls) as last eqn:L.
      destruct E;subst.
      - apply Delimiter.progress. exact K.
      - eapply flat;eassumption.
      - eapply Opening.nest;eassumption.
      - eapply Opening.test;eassumption.
    Qed.
  End Semantics.
End Activation.
