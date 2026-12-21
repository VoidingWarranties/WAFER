(* SPDX-License-Identifier: Apache-2.0 *)
(* A cut is either reset or the state after executing one table row.
   The arithmetic unit retains its last operands, so carry the previous
   row and response through the proof. Everything else is fixed. *)
From WAFER Require Export TreeBus.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Processor Mirror Words PhysicalState Peripheral.
Module TreeCut.
  Import TreeBus TreeControl.
  Local Open Scope N_scope.
  Definition node:=option (N*N).
  Definition pc (o:node):=match o with None=>0|Some (k,z)=>next k z end.
  Definition stop (o:node):=match o with None=>false|Some _=>pc o=?0 end.
  Definition slots_at (o:node):=
    match o with
    | None=>TreeBus.empty
    | Some (k,z)=>
      let u:=next k z in let op:=if u=?0 then 0 else instruction u in
      Slots u u op 281474976710656 281479271678021 844424930132047 None end.
  Definition base pairs:=fold_left (fun r p=>BankArray.put r (fst p) (snd p)) pairs BankArray.blank.
  Definition registers_at (o:node):=match o with
    | None=>BankArray.blank
    | Some (k,z)=>
      let common:=[(LebReturn,5);(Pages,1);(MaxPages,1);(Groups,10);
        (A,k);(B,z);(C,k+z);(Count,32)] in
      if stop o then base ([(State,10);(Resume,3);(Op,11);(SP,1);(Header,242)]++common)
      else base ([(State,6);(Resume,47);(Op,16);(SP,3);(FP,2);(CP,3);(BP,3);
        (Header,250);(Data,196610)]++common)
    end.
  Definition file_at o:=BankArray.view (registers_at o).
  Definition source o:=Rapid.Frame (slots_at o,false) (registers_at o) 0.
  Definition target o:=Rapid.Frame (slots_at o,true) (registers_at o) 0.
  Definition slot_dec (a b:slots):{a=b}+{a<>b}.
  Proof. decide equality;try apply N.eq_dec;decide equality;apply N.eq_dec. Defined.
  Definition same_regs s t:=forallb (fun r=>BankArray.read s r=?BankArray.read t r)
    Hardware.registers.
  Lemma regs_ok s t:same_regs s t=true -> BankArray.view s=BankArray.view t.
  Proof.
    intro H. unfold BankArray.view. apply PhysicalState.same.
    intros r V. assert (I:In r Hardware.registers) by (destruct r;cbv;repeat (first [left;reflexivity|right])).
    pose proof (proj1 (forallb_forall _ _) H _ I) as E.
    apply N.eqb_eq in E. unfold BankArray.read in E. now rewrite V in E.
  Qed.
  Local Opaque BankArray.view.
  Lemma shape o:BankArray.shape (registers_at o).
  Proof.
    destruct o as [[k z]|];[cbn [registers_at];destruct (stop _)|];reflexivity.
  Qed.
  Lemma safe o:PortExtension.live (file_at o).
  Proof.
    intros _. unfold file_at. rewrite <-BankArray.link.
    destruct o as [[k z]|];[cbn [registers_at];destruct (stop _)|];discriminate.
  Qed.
  Lemma halted o:stop o=true ->
    file_at o State=number Halt /\ file_at o Status=0 /\ x0 (slots_at o)=0.
  Proof.
    destruct o as [[k z]|];[|discriminate]. intro H. unfold file_at.
    rewrite <-!BankArray.link. cbn [registers_at slots_at]. rewrite H.
    cbn [stop pc] in H. rewrite H. apply N.eqb_eq in H. rewrite H. now repeat split.
  Qed.
  Definition after o z:node:=Some (pc o,z).
  Definition fuel o z:=(match o with None=>121|Some _=>0 end)+
    (if stop (after o z) then 128 else 200).
  Definition cycles o z:=(match o with None=>457|Some _=>0 end)+
    (if stop (after o z) then 488 else 704).
  Definition io o z:=trial (instruction (pc o)) z.
  Definition verifies o z:=
    match Rapid.replay (io o z) (fuel o z) (source o) with
    | None=>false
    | Some r=>
      let '(u,b):=Rapid.bank r in let a:=after o z in
      b && (Rapid.elapsed r=?cycles o z) &&
        (if slot_dec u (slots_at a) then true else false) &&
        same_regs (Rapid.regs r) (registers_at a)
    end.
  Definition cuts:=None::map (@Some (N*N)) TreeWasm.pairs.
  Definition checks:=flat_map (fun o=>map (fun z=>(o,z))
    (filter (fun z=>negb (stop o) && small (pc o) z) TreeWasm.replies)) cuts.
  Theorem exhaust:List.length checks=232%nat /\
    forallb (fun w=>verifies (fst w) (snd w)) checks=true.
  Proof. vm_compute. now split. Qed.
  Definition at_row o k:=In o cuts /\ stop o=false /\ pc o=k.
  Lemma covers o k z:at_row o k -> small k z=true -> verifies o z=true.
  Proof.
    intros [I [T <-]] S. assert (H:In (o,z) checks).
    { apply in_flat_map. exists o. split;[exact I|].
      apply in_map_iff. exists z. split;[reflexivity|]. apply filter_In.
      split;[|now rewrite T,S]. apply in_map_iff.
      exists (N.to_nat z). split;[apply N2Nat.id|]. apply in_seq.
      unfold small in S. destruct (pc o=?ret);apply N.leb_le in S;lia. }
    exact (proj1 (forallb_forall _ _) (proj2 exhaust) _ H).
  Qed.
  Lemma successor o k z:at_row o k -> active k=true -> small k z=true ->
    In (after o z) cuts /\ pc (after o z)=next k z /\ stop (after o z)=(next k z=?0).
  Proof.
    intros [_ [_ <-]] A B. split;[|now split]. right. unfold after. apply in_map. now apply TreeWasm.contained.
  Qed.
End TreeCut.
