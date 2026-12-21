(* SPDX-License-Identifier: Apache-2.0 *)
(* Host execution is an explicit interface, parametrized by a state
   type, with the relation to WasmCert's host_application below. *)
From WAFER Require Export HostReply.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Retire BranchPrefix CallPrefix.
Module HostService.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module D:=Mailbox.
  Module F:=FrameClock.
  Module U:=ReturnClock.
  Module T:=MoveTop.
  Module H:=HostReply.
  Definition keep snap out :=
    forall r a, r=3 \/ r=2 \/ r=6 \/ r=7 \/ r=9 ->
       Snapshot.get out r a=Snapshot.get snap r a.
  Definition save s out d v :=
    T.save (D.reply out (s Aux) (H.answer v)) (F.first s d) v.
  Definition fuel v := (28+(14+(29+(14+H.cost v))))%nat.
  Record resumed s d n m v t : Prop := {
    live:ordinary t;
    phase:t State=number Fetch;
    stack:t SP=F.first s d+N.of_nat (length (T.vals v));
    ip:t PC=s PC;
    frame:t FP=s FP;
    control:t CP=s CP;
    base:t BP=s BP;
    size:Launch.loaded t n m
  }.
  Section Physical.
    Context {X:Type} (rom mut:list N) (run:D.handler X).
    Local Notation io:=(D.external rom mut run).
    Local Notation route:=(D.route rom mut run).
    Lemma goto_host snap s d :
      ordinary s -> s State=number Call -> F.provided snap (s Aux) d -> F.room s d ->
      F.entry d=0 ->
      exists t,path rom mut snap s 28 (F.make snap s d) t /\
        ordinary t /\ t State=number Enter /\ t PC=0 /\ t Aux=s Aux /\
        t FP=F.first s d /\ t SP=F.height s d /\ t BP=s CP+1.
    Proof.
      intros O S V G Q. pose proof (F.call_frame rom mut _ _ _ O S V) as W.
      rewrite (proj2 (F.fit _ _ (proj1 O)) G) in W.
      destruct W as [t [T0 [X0 [S0 [F0 A0 C0 B0 P0 Y0 W0]]]]].
      unfold F.remaining in Y0. rewrite Q in Y0,P0. exists t. auto 9.
    Qed.
    Theorem failure x snap s d :
      ordinary s -> s State=number Call -> F.provided snap (s Aux) d -> F.room s d ->
      F.entry d=0 ->
      run x (F.make snap s d) (s Aux) (F.first s d) (F.height s d)=None ->
      exists es, Closed.run io 43 (D.wrap x snap) Idle s=
        Some (Closed.Result (D.wrap x (F.make snap s d)) 10 es 43).
    Proof.
      intros O S V G Q K.
      destruct (goto_host _ _ _ O S V G Q) as [t [T0 [X0 [S0 [P0 [A0 [F0 [W0 B0]]]]]]]].
      rewrite <-A0,<-F0,<-W0 in K.
      destruct (D.refused rom mut run _ _ _ X0 S0 P0 K) as [u [T1 [J E]]].
      destruct (D.lift rom mut run x _ _ _ _ _ T0 ltac:(now rewrite S0)) as [es T2].
      pose proof (Unwind.finish io (D.wrap x (F.make snap s d)) _ J ltac:(lia)) as W.
      rewrite E in W. pose proof (Path.completes _ _ _ _ _ _ _ _ _ _ _ (Path.compose T2 T1) W) as R0.
      unfold Path.add in R0. cbn [Closed.log Closed.finish Closed.state Closed.status Closed.clocks] in R0.
      eexists;exact R0.
    Qed.

    Theorem success x snap s d y out v n m :
      ordinary s -> s State=number Call -> F.provided snap (s Aux) d -> F.room s d ->
      F.entry d=0 -> F.result d=T.has v ->
      run x (F.make snap s d) (s Aux) (F.first s d) (F.height s d)=Some (y,out,H.answer v) ->
      keep (F.make snap s d) out -> Launch.bounds out n m ->
      F.first s d+N.of_nat (length (T.vals v))<=65535 ->
      exists t,route x snap s (fuel v) y (save s out d v) t /\ resumed s d n m v t.
    Proof.
      intros O S V G Q A K L0 Z E.
      destruct (goto_host _ _ _ O S V G Q) as [t [T0 [X0 [S0 [P0 [A0 [F0 [W0 B0]]]]]]]].
      rewrite <-A0,<-F0,<-W0 in K.
      destruct (D.accepted rom mut run x _ t y out _ X0 S0 P0 K)
        as [T1 [X1 [S1 [A1 [_ [[_ [F1 [B1 _]]] P1]]]]]].
      set (u:=StackPort.result t) in *.
      destruct (H.returned rom mut out u v n m X1 S1 Z)
        as [w [T2 [X2 [S2 [Y2 [L2 [J2 [F2 [B2 [C2 P2]]]]]]]]]].
      rewrite A1,A0 in T2. rewrite A0 in T1.
      set (data:=D.reply out (s Aux) (H.answer v)) in *.
      assert (R0:U.linked data w s (T.has v)).
      { split;[exact (proj1 O)|]. split;[lia|].
        unfold data,D.reply. rewrite Snapshot.distinct by lia.
        rewrite L0 by auto. unfold F.make,F.saved. rewrite A. apply Snapshot.written. }
      destruct (H.deliver rom mut data w s v X2 S2 R0 ltac:(lia) ltac:(lia) Y2
        ltac:(unfold H.room;lia)) as [z [T3 [X3 [S3 [R3 Y3]]]]].
      assert (Y4:w FP=F.first s d) by lia. rewrite Y4 in T3,Y3.
      exists z. split.
      - pose proof (D.lift rom mut run x _ _ _ _ _ T0 ltac:(now rewrite S0)) as Z0.
        assert (Z1:route x (F.make snap s d) t 14 y data u) by (eexists;exact T1).
        pose proof (D.lift rom mut run y _ _ _ _ _ T2 ltac:(now rewrite S2)) as Z2.
        pose proof (D.lift rom mut run y _ _ _ _ _ T3 ltac:(now rewrite S3)) as Z3.
        exact (D.join _ _ _ _ _ _ _ _ _ _ _ _ _ _ Z0 (D.join _ _ _ _ _ _ _ _ _ _ _ _ _ _ Z1
           (D.join _ _ _ _ _ _ _ _ _ _ _ _ _ _ Z2 Z3))).
      - destruct R3 as [C3 F3 B3 P3 [L3 M3]]. constructor;try assumption.
        unfold Launch.loaded. now rewrite L3,M3.
    Qed.
  End Physical.

  Lemma arity v : N.of_nat (length (T.vals v))=flag (T.has v).
  Proof. destruct v;reflexivity. Qed.
  Lemma retains s snap d out v :
    keep (F.make snap s d) out ->
    forall r a, (r=2 /\ a<F.first s d) \/ (r=3 /\ a < s CP) \/ r=6 \/ r=7 \/ r=9 ->
       Snapshot.get (save s out d v) r a=Snapshot.get snap r a.
  Proof.
    intros K r a A. unfold save.
    destruct v as [v|];cbn [T.save];unfold StackPort.added;
      repeat rewrite Snapshot.distinct by lia;
      unfold D.reply;rewrite Snapshot.distinct by lia;rewrite K by lia;
      unfold F.make;apply Snapshot.distinct;lia.
  Qed.
  Section Semantics.
    Context {hf:eqtype.Equality.type} (h:host hf).
    Local Notation X:=(eqtype.Equality.sort (host_state h)).
    Local Notation State0:=(store_record (eqtype.Equality.sort hf)).
    Context (run:D.handler X) (rel:Snapshot.store -> instance -> State0 -> Prop).
    (* This interface is the host's obligation. It allows effects in the
       shared table, globals and linear memory. Storage faults abort the
       invocation and are distinguished from ordinary Wasm reductions. *)
    Definition service :=
      forall (x y:X) snap st idx fp args i addr t1 t2 fn out data,
      rel snap i st -> nth_error (inst_funcs i) (N.to_nat idx)=Some addr ->
      nth_error (s_funcs st) addr=Some (FC_func_host (Tf t1 t2) fn) ->
      length t1=length args -> NativeCall.arguments snap fp args ->
      run x snap idx fp (fp+N.of_nat (length args))=Some (y,out,data) ->
      exists st' v n m, keep snap out /\ rel out i st' /\ Launch.bounds out n m /\
        data=H.answer v /\ length t2=length (T.vals v) /\
        @host_application hf h x st (Tf t1 t2) fn args y (Some (st',result_values (T.vals v))).
    Theorem invoke rom mut x snap s d st f args addr t1 t2 fn :
      service -> ordinary s -> s State=number Call ->
      F.provided snap (s Aux) d -> F.room s d -> F.entry d=0 ->
      nth_error (inst_funcs (f_inst f)) (N.to_nat (s Aux))=Some addr ->
      nth_error (s_funcs st) addr=Some (FC_func_host (Tf t1 t2) fn) ->
      length t1=length args -> F.args d=N.of_nat (length args) ->
      flag (F.result d)=N.of_nat (length t2) ->
      NativeCall.arguments snap (F.first s d) args ->
      rel (F.make snap s d) (f_inst f) st -> F.first s d+N.of_nat (length t2)<=65535 ->
      (exists es,Closed.run (D.external rom mut run) 43 (D.wrap x snap) Idle s=
          Some (Closed.Result (D.wrap x (F.make snap s d)) 10 es 43)) \/
      (exists y st' v out t n m,
        @reduce hf h x st f (seq.cat (v_to_e_list args) [AI_invoke addr])
          y st' f (v_to_e_list (T.vals v)) /\
        D.route rom mut run x snap s (fuel v) y (save s out d v) t /\
        resumed s d n m v t /\ keep (F.make snap s d) out /\ rel out (f_inst f) st').
    Proof.
      intros A O S V G Q J C0 E F0 B0 T0 R0 K.
      destruct (run x (F.make snap s d) (s Aux) (F.first s d) (F.height s d))
        as [[[y out] data]|] eqn:Y0;[right|left;exact (failure _ _ _ _ _ _ _ O S V G Q Y0)].
      assert (D0:F.first s d+N.of_nat (length args)=F.height s d)
        by (unfold F.first;destruct G;lia).
      assert (X0:NativeCall.arguments (F.make snap s d) (F.first s d) args).
      { intros j v W. unfold F.make. rewrite Snapshot.distinct by lia. exact (T0 _ _ W). }
      destruct (A x y _ _ _ _ _ _ _ _ _ _ _ _ R0 J C0 E X0 ltac:(rewrite D0;exact Y0))
        as [st' [v [n [m [L0 [W0 [G0 [H0 [K0 App]]]]]]]]].
      subst data. rewrite K0 in B0,K. rewrite arity in B0.
      assert (B1:F.result d=T.has v) by
        (destruct (F.result d),(T.has v);try reflexivity;discriminate).
      destruct (success rom mut run _ _ _ _ _ _ _ _ _ O S V G Q B1 Y0 L0 G0 K)
        as [t [P0 A0]].
      exists y,st',v,out,t,n,m. split;[|exact (conj P0 (conj A0 (conj L0 W0)))].
      exact (@r_invoke_host_success hf h addr _ fn t1 t2 _ args _ _ st st' _ f x y
        C0 eq_refl eq_refl eq_refl E K0 App).
    Qed.
  End Semantics.
End HostService.
