(* SPDX-License-Identifier: Apache-2.0 *)
(* Each observed turn includes the active guest clocks and the complete
   callback history. Status 9 has a separate embedding outcome. The next
   turn can only follow a successful start or a resumable export call. *)
From WAFER Require Export ArenaTrial.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module ArenaGuest.
  Import EchoCheck.
  Local Open Scope N_scope.
  Local Opaque Rapid.run QuickLogic.update EchoGuest.device Compact.predict
    EchoGuest.reset EchoGuest.prepare.
  Definition resume q c:=match q:EchoChoice.command with None=>c=?0|_=>negb (c=?10) end.
  Lemma continues a q c:EchoChoice.key a=q -> resume q c=true -> Session.may_continue a c.
  Proof.
    intros <-. unfold EchoChoice.key,resume,Session.may_continue. destruct (Session.key a);cbn [option_map].
    - rewrite negb_true_iff,N.eqb_neq. intro K. split;[assumption|discriminate].
    - rewrite N.eqb_eq. intro E. split;[lia|auto].
  Qed.
  Fixpoint check g io first prev cs:=
    match cs with
    | []=>match EchoChoice.mandatory g first with None=>true|_=>false end
    | c::tail=>
      match EchoChoice.choose g first (input c) with
      | None=>false
      | Some a=>
        match Rapid.run io (clocks c) (EchoGuest.reset g prev a) with
        | None=>false
        | Some (m,s,k)=>
          (s=?status c) && (k=?clocks c) && same (read a s m) (bits c) &&
          agree (events (fst m)) (calls c) &&
          match tail with []=>true|_=>resume (input c) s end &&
          check g io false (Some m) tail end end
    end.
  Definition execution g:=check g (Protection.limited false (EchoGuest.device g)).
  Theorem replay g first prev cs:HostModule.ready g -> execution g first prev cs=true ->
    forall original,RamPort.both EchoRam.paired prev original ->
    exists ts,EchoWire.sequence g first original ts /\ map output ts=cs.
  Proof.
    intro V. unfold execution. revert first prev.
    induction cs as [|c cs IH];intros first prev E original B;cbn [check] in E.
    - exists []. split;[|reflexivity]. apply EchoWire.stop,EchoChoice.optional.
      destruct (EchoChoice.mandatory g first);[discriminate|reflexivity].
    - destruct (EchoChoice.choose _ _ _) as [a|] eqn:L;[|discriminate].
      destruct (EchoChoice.allowed _ _ _ _ L) as [A K].
      destruct (Rapid.run _ _ _) as [[[m s] k]|] eqn:R;[|discriminate].
      rewrite !andb_true_iff,!N.eqb_eq,equal,exact_log in E.
      destruct E as [[[[[H G] W] Q] U] E].
      destruct (succeeded g prev original a _ m s k V B R) as [z [J [M [T I]]]].
      destruct (IH false (Some m) E (Some (Closed.state z)) M) as [ts [S F]].
      exists ((a,z)::ts). split.
      + econstructor;[exact A|exact J| |exact S].
        intro N. rewrite T. apply (continues _ _ _ K). subst cs. now destruct ts.
      + cbn [map]. rewrite F. f_equal. apply (returns _ _ m _ K);[congruence|congruence|exact M| |exact Q].
        now rewrite T.
  Qed.
  Definition test t rs:=if ArenaStamp.verdict t=?1 then
    match ArenaTrial.outcome t with
    | TreeStage.Admit g=>execution g true None rs|_=>false end
    else match rs with []=>true|_=>false end.
  Definition record t rs:=ArenaTrial.valid t ->
    match ArenaTrial.outcome t with
    | TreeStage.Admit g=>exists ts,TreeEchoWire.sequence g true None ts /\ map output ts=rs
    | _=>rs=[] end.
  Theorem saved t rs:test t rs=true -> record t rs.
  Proof.
    unfold test,record. intros E [_ [_ [K D]]]. rewrite <-K in E.
    destruct (ArenaTrial.outcome t) as [g|r| | | ].
    - change (execution g true None rs=true) in E.
      destruct (replay _ _ _ _ (proj1 (TreeStage.granted _ _ _ _ D)) E None I)
        as [ts [S F]]. exists ts. exact (conj (TreePilot.transfer _ _ _ _ S) F).
    - destruct r,rs;try reflexivity;discriminate.
    - destruct rs;[reflexivity|discriminate].
    - destruct rs;[reflexivity|discriminate].
    - destruct rs;[reflexivity|discriminate].
  Qed.
  Fixpoint tests ts ss:=match ts,ss with
    | [],[]=>true
    | t::ts,r::ss=>test t r && tests ts ss
    | _,_=>false end.
  Theorem verify ts ss:tests ts ss=true -> Forall2 record ts ss.
  Proof.
    revert ss. induction ts;intros [|r ss] E;try discriminate;constructor;
      apply andb_true_iff in E as [T K];[exact (saved _ _ T)|exact (IHts _ K)].
  Qed.
End ArenaGuest.
