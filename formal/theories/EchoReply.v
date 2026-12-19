(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export EchoRam HostService StackTypes.
From Wasm Require Import datatypes operations typing opsem.
From Coq Require Import List NArith Bool Lia.
Import ListNotations.
Module EchoReply.
  Local Open Scope N_scope.
  Definition result vs r:=option_map (EchoHost.pick vs) r.
  Definition signature vs r:=Tf (map typeof vs) (BlockStart.types r).
  Lemma returned vs r:
    MoveTop.vals (result vs r)=EchoHost.response vs (signature vs r) /\
    StackTypes.types (MoveTop.vals (result vs r))=BlockStart.types r /\
    EchoWords.reply vs (BlockStart.types r)=Some (HostReply.answer (result vs r)).
  Proof.
    destruct r;[|now repeat split]. split;[reflexivity|]. split;[|reflexivity].
    change ([typeof (EchoHost.pick vs v)]=[v]). now rewrite EchoHost.scalar.
  Qed.
  Theorem applies vs r x s:
    @host_application EchoHost.hf EchoHost.service x s (signature vs r) tt vs (vs::x)
      (Some (s,result_values (MoveTop.vals (result vs r)))).
  Proof. rewrite (proj1 (returned vs r)). apply EchoHost.replies. Qed.
  Section Service.
    Context (decode:EchoWords.codec) (types:list function_type).
    Hypothesis inverse:forall v,decode (typeof v) (Linear.raw v)=v.
    Local Notation service:=(EchoRam.handler decode types).
    Theorem transfer x m idx fp vs r:
      nth_error types (N.to_nat idx)=Some (signature vs r) ->
      NativeCall.arguments m fp vs ->
      service x m idx fp (fp+N.of_nat (length vs))=
        if EchoRam.safe (Snapshot.get m) then Some (vs::x,m,HostReply.answer (result vs r))
        else None.
    Proof.
      intros H K. unfold EchoRam.handler. unfold signature in H.
      now rewrite (EchoWords.answers _ _ _ _ _ _ _ _ inverse H K),(proj2 (proj2 (returned vs r))).
    Qed.
    Theorem selection x m idx fp sp y t v:
      service x m idx fp sp=Some (y,t,v) ->
      EchoRam.safe (Snapshot.get t)=true /\ m=t /\
      exists fs,nth_error types (N.to_nat idx)=Some fs.
    Proof.
      unfold EchoRam.handler,EchoWords.callback.
      destruct (nth_error types (N.to_nat idx)) as [[ps rs]|] eqn:T;[|discriminate].
      destruct (_ =? _);[|discriminate].
      destruct (EchoWords.values _ _ _ _) as [ws|];[|discriminate].
      destruct (EchoWords.reply ws rs);[|discriminate]. cbn [option_map].
      destruct (EchoRam.safe _) eqn:E;[|discriminate].
      intro H. inversion H;subst. split;[exact E|]. split;[reflexivity|eexists;reflexivity].
    Qed.
  End Service.
End EchoReply.
