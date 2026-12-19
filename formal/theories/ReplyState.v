(* SPDX-License-Identifier: Apache-2.0 *)
(* The transient mailbox is distinct from the frozen descriptor space.
   Recover the suspended caller after a host operation on shared objects. *)
From Sable Require Export Callback.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine Retire World.
Import Sable.Display.Display.
Module ReplyState.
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
  Lemma reply {Y0} p (st:store_record Y0) out idx data :
    objects p st out -> objects p st (I.reply out idx data).
  Proof.
    intros [A0 B0 C0 D0]. constructor.
    - intros r a V. unfold I.reply. rewrite Snapshot.distinct by (unfold static in *;lia). now apply A0.
    - intros j a Y0'. destruct (B0 _ _ Y0') as [g [K V]]. now exists g.
    - exact C0.
    - intro T0. destruct (D0 T0) as [j [ids [mem [U0 [V Y]]]]].
      exists j,ids,mem. split;[exact U0|]. split;[exact V|].
      eapply memory_equal;[exact Y|reflexivity|intros;reflexivity].
  Qed.
  Lemma limits c d out v n top t :
    A.resumed c d n top v t -> Launch.bounds out n top -> sync t (A.save c out d v).
  Proof.
    intros G L. pose proof (Initial.limits _ _ _ _ L (A.size _ _ _ _ _ _ G)) as K.
    apply (agrees _ _ _ _ K eq_refl eq_refl). destruct v;reflexivity.
  Qed.
  Lemma resumed {hf:eqtype.Equality.type} p root (st:store_record (eqtype.Equality.sort hf))
    m s pt cs args r j c d out v n top t :
    W.request p m s j c pt args r -> C.agrees p m s (Q.returns pt) cs ->
    C.root (Q.returns pt) cs=root -> F.first c d=W.bound c pt ->
    @D.prepared hf true p st -> objects p st out ->
    A.resumed c d n top v t -> Launch.bounds out n top ->
    A.keep (F.make m c d) out -> S.types (T.vals v)=sigs r ->
    @R.invariant hf true p root st (A.save c out d v) t (Q.resume pt (T.vals v)) cs.
  Proof.
    intros [[_ _ _ Live [Cc [Fc [Bc _]]] _ _ _] Wait] Ag Root X E O G L K Ty.
    pose proof (C.bounds _ _ _ _ _ Wait) as [L0 [L1 [L2 L3]]].
    pose proof Wait as [_ [Take [Pc _]]].
    pose proof (A.retains _ _ _ _ v K) as Keep.
    pose proof (limits _ _ _ _ _ _ _ G L) as J.
    destruct G as [O0 S0 Y Pc0 Fp Cp Bp _].
    constructor;[exact E| | |exact Root].
    - split.
      + exact (objects_scratch _ _ _ _ (reply _ _ _ _ _ O) (proj1 (Jump.keep _ _ _))).
      + split;[exact J|]. apply (Q.waited _ _ _ _ _ _ _ _ Wait Ty Fp Bp Cp).
        * intros. apply Keep;lia.
        * intros. apply Keep;lia.
        * constructor.
          -- constructor;[exact O0|exact S0|congruence|]. destruct Pc as [A0 B0]. split;congruence.
          -- rewrite Y,X,app_length,Nat2N.inj_add. unfold W.bound,H.len. lia.
          -- rewrite Y. unfold A.save. apply T.pushed.
             rewrite X. apply (H.stack_agree _ _ _ _ Take). intros i D0 _.
             unfold I.reply. rewrite Snapshot.distinct by lia. rewrite K by lia.
             unfold F.make. apply Snapshot.distinct. lia.
    - refine (C.move _ _ _ _ _ _ _ Ag _ _ _);[split;intros;apply Keep;lia|congruence|congruence].
  Qed.
End ReplyState.
