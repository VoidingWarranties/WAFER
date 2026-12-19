(* SPDX-License-Identifier: Apache-2.0 *)
(* A host reduction changes both the host state and the Wasm store.
   Carry the very same transition through all suspended callers. *)
From Sable Require Export Behavior HostService.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine Retire World.
Import Sable.Display.Display.
Module Callback.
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
  Module J:=Journey.
  Module E:=PortExtension.
  Module A:=HostService.
  Module I:=Mailbox.
  Module U:=HostReply.
  Section Semantics.
    Context {hf:eqtype.Equality.type} (h:host hf).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Local Notation X:=(eqtype.Equality.sort (host_state h)).
    Definition edge x st expr y st' ys :=
      forall f,@reduce hf h x st f expr y st' f ys.
    Lemma around x st f expr y st' ys vs es :
      @reduce hf h x st f expr y st' f ys ->
      @reduce hf h x st f (Flow.surround vs expr es) y st' f (Flow.surround vs ys es).
    Proof. intro A0. exact (r_label (lh:=LH_base (rev vs) es) A0 eq_refl eq_refl). Qed.
    Lemma label x st f expr y st' ys n cont :
      @reduce hf h x st f expr y st' f ys ->
      @reduce hf h x st f [AI_label n cont expr] y st' f [AI_label n cont ys].
    Proof.
      intro A0. rewrite <-(app_nil_r expr),<-(app_nil_r ys).
      exact (r_label (lh:=LH_rec [] n cont (LH_base [] []) []) A0 eq_refl eq_refl).
    Qed.
    Lemma labels x st f expr y st' ys ls :
      @reduce hf h x st f expr y st' f ys ->
      @reduce hf h x st f (plug ls expr) y st' f (plug ls ys).
    Proof. revert expr ys. induction ls;intros expr ys G;[exact G|]. apply IHls,around,label,G. Qed.
    Lemma insert x st expr y st' ys pt :
      edge x st expr y st' ys ->
      edge x st (Q.insert pt expr) y st' (Q.insert pt ys).
    Proof. intros G f. apply r_local,label,labels,around,G. Qed.
    Lemma lift x st expr y st' ys cs :
      edge x st expr y st' ys -> edge x st (C.plug cs expr) y st' (C.plug cs ys).
    Proof.
      revert expr ys. induction cs as [|[c pt] cs IH];intros expr ys G;[exact G|].
      apply IH,insert,G.
    Qed.
    Definition signature args r:=Tf (map typeof args) (sigs r).
    Lemma invoke x st expr y st' result0 cs pt args addr r fn :
      W.reduction h x st expr st (C.plug cs (W.invoke pt args addr)) ->
      nth_error (s_funcs st) addr=Some (FC_func_host (signature args r) fn) ->
      @host_application hf h x st (signature args r) fn args y (Some (st',result0)) ->
      J.covers h true 1 x st expr y st' (C.plug cs (Q.insert pt (result_to_stack result0))).
    Proof.
      intros G K Y. split;[discriminate|].
      eapply Reductions.trans with (j:=1%nat);[|exact (Reductions.work _ _ _ _ _ _ G)|].
      2: { intro f. exists 1%nat. split;[apply le_n|apply Reductions.one].
           refine (lift _ _ _ _ _ _ _ (insert _ _ _ _ _ _ _ _) f). intro g.
           exact (@r_invoke_host_success hf h addr _ fn _ (sigs r) _ args _ _ _ _ _ g x y
             K eq_refl eq_refl eq_refl (map_length _ _) eq_refl Y). }
      lia.
    Qed.

    Theorem returns x st expr y st' v cs pt args addr r fn :
      W.reduction h x st expr st (C.plug cs (W.invoke pt args addr)) ->
      nth_error (s_funcs st) addr=Some (FC_func_host (signature args r) fn) ->
      @host_application hf h x st (signature args r) fn args y (Some (st',result_values (T.vals v))) ->
      J.covers h true 1 x st expr y st' (R.view (Q.resume pt (T.vals v)) cs).
    Proof.
      intros G K Y. unfold R.view. rewrite Q.inserted,stack_one.
      exact (invoke _ _ _ _ _ _ _ _ _ _ _ _ G K Y).
    Qed.
    Theorem traps x st expr cs pt args addr r fn :
      W.reduction h x st expr st (C.plug cs (W.invoke pt args addr)) ->
      nth_error (s_funcs st) addr=Some (FC_func_host (signature args r) fn) ->
      @host_application hf h x st (signature args r) fn args x (Some (st,result_trap)) ->
      J.covers h true 0 x st expr x st [AI_trap].
    Proof.
      intros G K Y.
      eapply J.trans;[|exact (invoke _ _ _ _ _ _ _ _ _ _ _ _ G K Y)|].
      2: { split;[discriminate|]. exact (Reductions.work _ _ _ _ _ _ (C.trap h x cs _ _
        (C.propagate h x pt st))). }
      lia.
    Qed.
  End Semantics.
End Callback.
