(* SPDX-License-Identifier: Apache-2.0 *)
(* Executable store. Protected code, word slots, permission map and
   byte-addressed linear memory share the backing map implementation. *)
From WAFER Require Export IndexRam.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Peripheral IndexRam.
Module RamPort.
  Local Open Scope N_scope.
  Definition page m:=data m 0 1.
  Definition pages m:=Words.clip 32 (page m).
  Definition limit m:=page m / 2^32.
  Definition global_key m a:=match get m 11 a with Some i=>i|None=>a end.
  Definition location m r a:=if r=?5 then global_key m a else a.
  Definition global m a:=get m 5 (global_key m a).
  Definition within m a n:=a+N.of_nat n<=?pages m*65536.
  Fixpoint gather m a (n:nat):=
    match n with O=>0 | S k=>data m 4 a+256*gather m (a+1) k end.
  Fixpoint scatter m a (n:nat) x:=
    match n with
    | O=>m
    | S k=>scatter (put m 4 a (x mod 256)) (a+1) k (x/256) end.
  Definition load t m (q:command):=
    let r:=Peripheral.region q in let a:=address q in let n:=size q in
    match r with
    | 1=>IndexRam.fetch t a n
    | 4=>if within m a n then Some (gather m a n) else None
    | 7=>if Nat.eqb n 4 then get m r a else None
    | _=>if Nat.eqb n 8 then get m r (location m r a) else None end.
  Definition store t m (q:command) v:=
    let r:=Peripheral.region q in let a:=address q in let n:=size q in
    match r with
    | 0=>if (a=?1) && Nat.eqb n 4 && (pages m<=?v) && (v<=?limit m) && (v<=?65536)
         then Some (put m 0 1 (limit m*2^32+v)) else None
    | 2|3=>if Nat.eqb n 8 && (a<?if r=?2 then 65535 else 32767) then Some (put m r a v) else None
    | 4=>if within m a n then Some (scatter m a n v) else None
    | 5=>if Nat.eqb n 8 && mutable t a then Some (put m r (global_key m a) v) else None
    | _=>None end.
  Definition device t:=Port ram (fun m q=>option_map (fun v=>(m,v)) (load t m q)) (store t).
  Section Simulation.
    Context (m:ram) (s:Snapshot.store).
    Hypothesis H:models m s.
    Lemma directed a:global_key m a=Snapshot.global_key s a.
    Proof. unfold global_key,Snapshot.global_key. now rewrite H. Qed.
    Lemma target r a:location m r a=Snapshot.location s r a.
    Proof. unfold location,Snapshot.location. now rewrite directed. Qed.
    Lemma global_read a:global m a=Snapshot.get s 5 (Snapshot.global_key s a).
    Proof. unfold global. now rewrite directed,H. Qed.
    Lemma read_bytes a n:gather m a n=Snapshot.gather s a n.
    Proof.
      revert a. induction n as [|n IH];intro a;[reflexivity|].
      cbn [gather Snapshot.gather]. now rewrite IH,(byte _ _ _ _ H).
    Qed.
    Lemma space a n:within m a n=Snapshot.memory_ok s a n.
    Proof.
      unfold within,pages,page,Snapshot.memory_ok,Snapshot.pages,Snapshot.page_info.
      now rewrite (byte _ _ _ _ H).
    Qed.
    Theorem fetch code flags q:load (program code flags) m q=Snapshot.fetch code s q.
    Proof.
      unfold load,Snapshot.fetch. cbv zeta. rewrite IndexRam.code,space,read_bytes,target,!H. reflexivity.
    Qed.
  End Simulation.
  Lemma write_bytes m s a n v:models m s -> models (scatter m a n v) (Snapshot.scatter s a n v).
  Proof.
    revert m s a v. induction n as [|n IH];intros m s a v H;[exact H|].
    exact (IH _ _ _ _ (IndexRam.write _ _ _ _ _ H)).
  Qed.
  Definition both {A B} (P:A->B->Prop) (a:option A) (b:option B):=
    match a,b with Some x,Some y=>P x y|None,None=>True|_,_=>False end.
  Lemma updated b m s:models m s -> both models (if b:bool then Some m else None)
    (if b then Some s else None).
  Proof. destruct b;[trivial|now split]. Qed.
  Theorem change m s code flags q v:models m s ->
    both models (store (program code flags) m q v) (Snapshot.change flags s q v).
  Proof.
    intro H. unfold store,Snapshot.change. cbv zeta.
    rewrite permission,(space _ _ H _ _),(directed _ _ H).
    unfold pages,limit,page,Snapshot.pages,Snapshot.limit,Snapshot.page_info.
    rewrite (byte _ _ _ _ H).
    destruct (Peripheral.region q) as [|[[[| |]|[| |]|]|[[| |]|[| |]|]|]];
      try exact I;apply updated;first [apply IndexRam.write|apply write_bytes];exact H.
  Qed.
  Record refines {A B} (P:A->B->Prop) (fast:port A) (model:port B):Prop:=Refines {
    reads:forall m s q,P m s ->
      both (fun a b=>P (fst a) (fst b) /\ snd a=snd b)
        (read fast m q) (read model s q);
    writes:forall m s q v,P m s ->
      both P (Peripheral.write fast m q v) (Peripheral.write model s q v)
  }.
  Theorem closed code flags:
    refines models (device (program code flags)) (Snapshot.closed code flags).
  Proof.
    constructor.
    - intros m s q H. cbn [device read Snapshot.closed].
      rewrite (fetch _ _ H). destruct (Snapshot.fetch _ _ _);[now split|exact I].
    - intros m s q v H. exact (change _ _ _ _ _ _ H).
  Qed.
End RamPort.
