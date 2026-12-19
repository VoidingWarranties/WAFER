(* SPDX-License-Identifier: Apache-2.0 *)
(* One active invocation. A host callback is run once on a complete
   write and may change shared objects. An ordinary read of its private
   result slot then retrieves the reply, without repeating the call. *)
From Sable Require Export PortExtension.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Retire BranchPrefix CallPrefix.
Module Mailbox.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition handler X := X -> Snapshot.store -> N -> N -> N -> option (X*Snapshot.store*N).
  Definition request (s:file):=s SP*65536+s FP.
  Definition command_for idx:=M.cmd Host idx.
  Definition reply snap idx v:=Snapshot.put snap 10 idx v.
  Lemma unpack s : backed s ->
    field 0 16 (request s)=s FP /\ field 16 16 (request s)=s SP.
  Proof.
    intro H. destruct (R.values _ H) as [A B0]. unfold request.
    rewrite NumWords.low. split.
    - change ((s SP*65536+s FP) mod 65536=s FP). symmetry. apply N.mod_unique with (s SP);lia.
    - change (((s SP*65536+s FP)/65536) mod 65536=s SP).
      replace ((s SP*65536+s FP)/65536) with (s SP) by (apply N.div_unique with (s FP);lia).
      apply N.mod_small;lia.
  Qed.
  Definition wrap {X} (x:X) (s:Snapshot.store):=(x,s).
  Section Services.
    Context {X:Type} (rom mut:list N) (run:handler X).
    Definition service (x:X) snap q v :=
      if (region q =? 10) && Nat.eqb (size q) 8 then
        match run x snap (address q) (field 0 16 v) (field 16 16 v) with
        | Some (y,t,b)=>Some (wrap y (reply t (address q) b))
        | None=>None end
      else None.
    Definition external := Port (X*Snapshot.store)
      (fun p q=> option_map (fun sv=>(wrap (fst p) (fst sv),snd sv))
          (Peripheral.read (Snapshot.closed rom mut) (snd p) q))
      (fun p q v=>match Peripheral.write (Snapshot.closed rom mut) (snd p) q v with
        | Some out => Some (wrap (fst p) out)
        | None => service (fst p) (snd p) q v end).
    Theorem extends x : PortExtension.extends (Snapshot.closed rom mut) external (wrap x).
    Proof.
      split.
      - intros s q t v E. cbn [external Peripheral.read wrap fst snd] in *.
        now rewrite E.
      - intros s q v t E. cbn [external Peripheral.write wrap fst snd] in *.
        now rewrite E.
    Qed.
    Definition route x snap s n y out t :=
      exists es,Path.moves external (wrap x snap) Idle s n es (wrap y out) Idle t.
    Lemma lift x snap s n out t :
      path rom mut snap s n out t -> t State<>number Halt -> route x snap s n x out t.
    Proof.
      intros [es T] H. exists es.
      exact (proj2 (PortExtension.lift _ _ _ _ _ _ _ _ _ _ _ (extends x) T
        ltac:(intro E;contradiction))).
    Qed.
    Lemma join x snap s n y out t k z final u :
      route x snap s n y out t -> route y out t k z final u ->
      route x snap s (n+k) z final u.
    Proof. intros [es T] [fs D]. exists (es++fs). exact (Path.compose T D). Qed.
    Lemma invokes x snap s :
      backed s ->
      Peripheral.write external (wrap x snap) (command_for (s Aux)) (request s)=
        match run x snap (s Aux) (s FP) (s SP) with
        | Some (y,t,b)=>Some (wrap y (reply t (s Aux) b))
        | None=>None end.
    Proof.
      intro H. destruct (unpack s H) as [D A]. cbn [external Peripheral.write wrap fst snd].
      match goal with |- _ = ?w => change (service x snap (command_for (s Aux)) (request s)=w) end.
      unfold service. now rewrite D,A.
    Qed.
  End Services.

  Definition issue :=B.write Host B.idx 7 (cat (lit 32 0) (cat B.sp B.fp)) ImportCall.
  Lemma begin_call s :
    ordinary s -> s State=number Enter -> s PC=0 ->
    launched (step s) (128+M.header Host) (s Aux) ImportCall /\
    step s Data=request s /\
    step s Aux=s Aux /\ step s SP=s SP /\ fixed s (step s).
  Proof.
    intros O S E. assert (J:M.row s (execute issue s pins)).
    { intros r U D. rewrite (M.phase _ _ O S ltac:(M.free_state) r U D).
      change (Cycle.controller (number Enter)) with
        (either (Logic.is B.pc 0) issue (Logic.goto Clear)).
      unfold execute. rewrite Cycle.if_run.
      change (compute (Logic.is B.pc 0) s pins) with (flag (s PC =? 0)). now rewrite E. }
    split;[unfold launched;M.fields J|]. split;[M.fields J|].
    split;[M.fields J|]. split;[M.fields J|M.fixed_row J].
  Qed.
  Section Request.
    Context {X:Type} (rom mut:list N) (run:handler X).
    Local Notation io:=(external rom mut run).
    Lemma accepted x snap s y out v :
      ordinary s -> s State=number Enter -> s PC=0 ->
      run x snap (s Aux) (s FP) (s SP)=Some (y,out,v) ->
      let t:=StackPort.result s in
      Path.moves io (wrap x snap) Idle s 14 [Write (command_for (s Aux)) (request s)]
        (wrap y (reply out (s Aux) v)) Idle t /\
      ordinary t /\ t State=number ImportCall /\ t Aux=s Aux /\ t SP=s SP /\ fixed s t.
    Proof.
      intros O S H D t.
      destruct (begin_call _ O S H) as [L [V [A [K G]]]].
      pose proof (normal _ O ltac:(now rewrite S)) as J.
      pose proof (invokes rom mut run x snap s (proj1 O)) as R0. rewrite D in R0.
      assert (E:request s=step s Data mod Octets.radix (size (command_for (s Aux))))
        by (rewrite <-V;symmetry;apply N.mod_small;exact (bound _ (proj1 J) Data)).
      destruct (sending io _ _ _ _ J L eq_refl _ _ _ _ eq_refl eq_refl E R0) as [T [Q W]].
      split;[exact (Path.compose (pulse _ _ _ _ S eq_refl ltac:(discriminate)) T)|].
      exact (conj Q (conj W (conj A (conj K (Retire.trans _ _ _ G (Retire.write _)))))).
    Qed.
    Lemma refused x snap s :
      ordinary s -> s State=number Enter -> s PC=0 ->
      run x snap (s Aux) (s FP) (s SP)=None ->
      exists t,Path.moves io (wrap x snap) Idle s 14 [Failed (command_for (s Aux))]
        (wrap x snap) Idle t /\ t State=number Halt /\ t Status=10.
    Proof.
      intros O S H D. destruct (begin_call _ O S H) as [L [V G]].
      pose proof (normal _ O ltac:(now rewrite S)) as J.
      pose proof (invokes rom mut run x snap s (proj1 O)) as R0. rewrite D in R0.
      destruct (packet _ _ _ _ J L eq_refl) as [E A].
      change (Packet.cmd (step s)=command_for (s Aux)) in A.
      assert (W:PhysicalState.bit 7 (step s Header)=true) by (rewrite (proj1 (proj2 L));reflexivity).
      assert (Y0:WritePacket.width (step s)=8%nat)
        by (unfold WritePacket.width;rewrite (proj1 (proj2 L));reflexivity).
      assert (F:WritePacket.sent (step s)=request s)
        by (unfold WritePacket.sent;rewrite Y0,<-V;apply N.mod_small;exact (bound _ (proj1 J) Data)).
      rewrite <-F,<-A in R0. destruct (WritePacket.rejected io _ E W _ R0) as [t [T G0]].
      rewrite Y0,A in T. exists t. split;[|exact G0].
      exact (Path.compose (pulse _ _ _ _ S eq_refl ltac:(discriminate)) T).
    Qed.
  End Request.
End Mailbox.
