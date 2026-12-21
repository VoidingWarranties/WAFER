(* SPDX-License-Identifier: Apache-2.0 *)
(* A persistent register array for long concrete replays. Its theorem
   relies on the standard primitive array and uint63 interfaces. *)
From WAFER Require Export BatchClock BusStep.
From Coq Require Import NArith ZArith List Bool Lia Uint63.
From Coq Require PArray.
Import ListNotations Processor Mirror.
Module BankArray.
  Local Open Scope N_scope.
  Definition table:=PArray.array N.
  Definition index r:int:=match r with
    | State=>0%uint63 | Resume=>1%uint63 | LebReturn=>2%uint63 | Status=>3%uint63 | Op=>4%uint63
    | PC=>5%uint63 | Aux=>6%uint63 | Pages=>7%uint63 | MaxPages=>8%uint63 | SP=>9%uint63
    | FP=>10%uint63 | CP=>11%uint63 | BP=>12%uint63 | Y=>13%uint63 | Condition=>14%uint63
    | Arity=>15%uint63 | Header=>16%uint63 | Address=>17%uint63 | Data=>18%uint63 | Step=>19%uint63
    | HighGroup=>20%uint63 | Groups=>21%uint63 | NState=>22%uint63 | A=>23%uint63 | B=>24%uint63
    | C=>25%uint63 | EA=>26%uint63 | EB=>27%uint63 | Sign=>28%uint63 | Subtract=>29%uint63
    | Sticky=>30%uint63 | Count=>31%uint63 | Hits=>32%uint63 | Done=>33%uint63 | Fault=>34%uint63
    | Out=>35%uint63 | IO=>36%uint63 | OE=>37%uint63
    end.
  Definition shape (m:table):=PArray.length m=38%uint63.
  Definition blank:=PArray.make 38%uint63 0.
  Definition get (m:table) r:=PArray.get m (index r).
  Definition put (m:table) r v:=PArray.set m (index r) v.
  Definition view m:=PhysicalState.clear (get m).
  Lemma size:shape blank.
  Proof. unfold shape,blank. rewrite PArray.length_make. reflexivity. Qed.
  Lemma zero:view blank=PhysicalState.empty.
  Proof.
    apply PhysicalState.same. intros r _. unfold get,blank. apply PArray.get_make.
  Qed.
  Lemma room m r v:shape m -> shape (put m r v).
  Proof. unfold shape,put. now rewrite PArray.length_set. Qed.
  Lemma range m r:shape m -> (index r <? PArray.length m)%uint63=true.
  Proof. intros H. unfold shape in H. rewrite H. destruct r;reflexivity. Qed.
  Definition reg_at i:=nth (Z.to_nat (Uint63.to_Z i)) registers State.
  Lemma inverse r:reg_at (index r)=r.
  Proof. destruct r;reflexivity. Qed.
  Lemma update m r v i:shape m ->
    get (put m r v) i=if reg_eq_dec r i then v else get m i.
  Proof.
    intro H. unfold get,put. destruct (reg_eq_dec r i) as [->|D].
    - apply PArray.get_set_same,range,H.
    - apply PArray.get_set_other. intro E. apply (f_equal reg_at) in E. now rewrite !inverse in E.
  Qed.
  Definition read m r:=if observation r then 0 else get m r.
  Lemma link m r:read m r=view m r.
  Proof. unfold view. now rewrite PhysicalState.read_clear. Qed.
  Definition patch m t v k:=
    put (put (put (put m State t) Address 0) Data v) Step k.
  Lemma fitted m t v k:shape m -> shape (patch m t v k).
  Proof. intro B. unfold patch. now repeat apply room. Qed.
  Theorem stage m t v k:shape m ->
    view (patch m t v k)=BusStep.stage (view m) t 0 v k.
  Proof.
    intro B. unfold patch,BusStep.stage. apply PhysicalState.same.
    intros r E. rewrite !update by (repeat apply room;exact B).
    unfold view. destruct r;try discriminate;try reflexivity;now rewrite PhysicalState.read_clear.
  Qed.
End BankArray.
