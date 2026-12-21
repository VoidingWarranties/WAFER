(* SPDX-License-Identifier: Apache-2.0 *)
(* A successful port response has exactly the type of the host
   closure at the dispatched address. No table or descriptor ID is
   accepted as a substitute for the declared function type. *)
From WAFER Require Export EchoReply Procedures.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module EchoTyped.
  Local Open Scope N_scope.
  Definition types p:=tc_func_t (declarations p).
  Theorem declared p (s:EchoHost.store) idx addr t u fn:
    @Procedures.prepared EchoHost.hf true p s ->
    nth_error (inst_funcs (inst p)) (N.to_nat idx)=Some addr ->
    nth_error (s_funcs s) addr=Some (FC_func_host t fn) ->
    nth_error (types p) (N.to_nat idx)=Some u ->
    t=u.
  Proof.
    intros [L _] A F J. destruct u as [ps rs].
    destruct (Links.direct _ _ L _ _ _ J) as [b [g [r [B [G [V _]]]]]].
    assert (b=addr) by congruence. subst b.
    assert (g=FC_func_host t fn) by congruence. subst g. exact V.
  Qed.
  Section Port.
    Context (decode:EchoWords.codec) (p:program).
    Hypothesis inverse:forall v,decode (typeof v) (Linear.raw v)=v.
    Local Notation run:=(EchoRam.handler decode (types p)).
    Theorem delivered (s:EchoHost.store) x m idx fp vs addr r fn y t v:
      @Procedures.prepared EchoHost.hf true p s ->
      nth_error (inst_funcs (inst p)) (N.to_nat idx)=Some addr ->
      nth_error (s_funcs s) addr=Some (FC_func_host (EchoReply.signature vs r) fn) ->
      NativeCall.arguments m fp vs ->
      run x m idx fp (fp+N.of_nat (length vs))=Some (y,t,v) ->
      EchoRam.safe (Snapshot.get m)=true /\ t=m /\ y=vs::x /\
      v=HostReply.answer (EchoReply.result vs r).
    Proof.
      intros P A F I R.
      destruct (EchoReply.selection _ _ _ _ _ _ _ _ _ _ R) as [B [<- [fs G]]].
      rewrite <-(declared _ _ _ _ _ _ _ P A F G) in G.
      rewrite (EchoReply.transfer _ _ inverse _ _ _ _ _ _ G I),B in R.
      inversion R;subst. auto.
    Qed.
    Lemma safe m n k:Launch.bounds m n k -> EchoRam.safe (Snapshot.get m)=true.
    Proof.
      intros [L [K G]]. unfold EchoRam.safe. rewrite G. unfold Records.pair.
      replace ((k*2^32+n)/2^32) with k by (apply N.div_unique with n;lia).
      replace ((k*2^32+n) mod 2^32) with n by (apply N.mod_unique with k;lia).
      now rewrite andb_true_iff,!N.leb_le.
    Qed.
    (* Totality on a real host request uses the reverse coverage fact
       that every instance index has a declared type. *)
    Theorem answered (s:EchoHost.store) x m idx fp vs addr r fn n k:
      @Procedures.prepared EchoHost.hf true p s ->
      length (types p)=length (inst_funcs (inst p)) ->
      nth_error (inst_funcs (inst p)) (N.to_nat idx)=Some addr ->
      nth_error (s_funcs s) addr=Some (FC_func_host (EchoReply.signature vs r) fn) ->
      NativeCall.arguments m fp vs -> Launch.bounds m n k ->
      run x m idx fp (fp+N.of_nat (length vs))=
        Some (vs::x,m,HostReply.answer (EchoReply.result vs r)).
    Proof.
      intros P T A F I B.
      assert (L:nth_error (types p) (N.to_nat idx)<>None).
      { rewrite nth_error_Some,T. apply nth_error_Some. congruence. }
      destruct (nth_error (types p) (N.to_nat idx)) as [tf|] eqn:G;[|contradiction].
      rewrite <-(declared _ _ _ _ _ _ _ P A F G) in G.
      now rewrite (EchoReply.transfer _ _ inverse _ _ _ _ _ _ G I),(safe _ _ _ B).
    Qed.
  End Port.
End EchoTyped.
