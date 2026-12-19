(* SPDX-License-Identifier: Apache-2.0 *)
(* Frame conditions for all non-control instructions. A page change
   updates the live register as well as the external page count. *)
From Sable Require Export World.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror PhysicalState Machine Retire World.
Module Effects.
  Local Open Scope N_scope.
  Definition retained m out base :=
    Snapshot.limit out=Snapshot.limit m /\
    forall r a,r<>4 -> r<>0 \/ a<>1 -> r<>2 \/ a<base ->
      Snapshot.get out r a=Snapshot.get m r a.
  Lemma protected m out base : Operands.intact m out base -> retained m out base.
  Proof.
    intro P. split;[apply (proj2 (page_info _ _ (P 0 1 ltac:(lia) ltac:(lia))))|].
    intros. now apply P.
  Qed.
  Lemma layout p m out base : immutable p m -> retained m out base -> immutable p out.
  Proof.
    intros A [_ B] r a R. rewrite B by (unfold static in *;lia). now apply A.
  Qed.
  Lemma preserved_slots {H} m out base (st:store_record H) i :
    Variables.globals m st i -> retained m out base -> Variables.globals out st i.
  Proof.
    intros A [_ B] j k K. destruct (A _ _ K) as [g [G T]]. exists g.
    split;[exact G|]. rewrite B by lia. exact T.
  Qed.
  Lemma protected_base m out s f base :
    live m s f base -> retained m out base -> preserved m out s f base.
  Proof.
    intros [_ L] [_ A]. unfold anchor in *. split;intros;apply A;lia.
  Qed.
  Lemma reload {H} p (st:store_record H) m s f base out t i ids mem :
    active p st m s f base -> inst_memory (inst p)=i::ids ->
    nth_error (s_mems st) i=Some mem -> Linear.represents out mem ->
    Pop.context s t -> Operands.intact m out base ->
    active p st out t f base /\ stable st st m out s t f f base.
  Proof.
    intros A U V W C I. destruct (coherent _ _ _ _ _ _ A) as [X Y Z R].
    split;[apply (active_objects _ _ _ _ _ _ _ _ A C I)|exact (stable_base _ _ _ _ _ _ _ (locals _ _ _ _ _ _ A) C I)].
    constructor.
    - exact (layout _ _ _ _ X (protected _ _ _ I)).
    - exact (preserved_slots _ _ _ _ _ Y (protected _ _ _ I)).
    - exact Z.
    - intros _. exists i,ids,mem. auto.
  Qed.
  Lemma store {hf:eqtype.Equality.type} p (st:store_record (eqtype.Equality.sort hf))
     m s f base out t i ids mem mem' :
    active p st m s f base -> inst_memory (inst p)=i::ids ->
    nth_error (s_mems st) i=Some mem -> Linear.represents out mem' ->
    PageInstruction.same s t -> t Pages=Snapshot.pages out -> retained m out base ->
    let st':=@MemoryStep.replace_mem hf st i mem' in
    active p st' out t f base /\ stable st st' m out s t f f base.
  Proof.
    intros [[X Y Z R] [A B] C L] U V W K D I st'. split.
    - destruct K as [_ [_ [F M]]]. constructor.
      + constructor.
        * exact (layout _ _ _ _ X I).
        * exact (preserved_slots _ _ _ _ _ Y I).
        * exact Z.
        * intros _. exists i,ids,mem'. split;[exact U|]. split;[|exact W].
          change (nth_error (seq.set_nth mem' (s_mems st) i mem') i=Some mem').
          now rewrite (proj2 (Variables.lookup_set _ _ _ (Variables.present _ _ _ V))),Nat.eqb_refl.
      + split;[exact D|]. now rewrite M,B,(proj1 I).
      + exact C.
      + apply (live_frame _ _ _ _ _ _ L F). intros. apply (proj2 I);lia.
    - constructor;[now apply protected_base|exact K|now split|reflexivity].
  Qed.

  Lemma local_shape f j v old :
    nth_error (f_locs f) j=Some old -> typeof v=typeof old ->
    shape f (Variables.changed f j v).
  Proof.
    unfold shape. cbn [Variables.changed f_locs]. generalize (f_locs f).
    induction j;intros [|x xs] L E;try discriminate.
    - inversion L;subst. cbn [seq.set_nth map]. now rewrite E.
    - cbn [seq.set_nth map]. now rewrite (IHj xs L E).
  Qed.
  Lemma local {H} p (st:store_record H) m s f base t j v old :
    active p st m s f base -> Pop.context s t ->
    nth_error (f_locs f) j=Some old -> typeof v=typeof old ->
    let out:=VariableClock.updated false s m (N.of_nat j) v in
    let g:=Variables.changed f j v in
    active p st out t g base /\ stable st st m out s t f g base.
  Proof.
    intros [O B C [L R]] K J V out g.
    pose proof (local_shape f j v _ J V) as T.
    pose proof (VariableClock.height _ _ K) as F.
    pose proof (Variables.present _ _ _ J) as I.
    split.
    - constructor.
      + apply (objects_scratch _ _ _ _ O). apply scratch_write;now left.
      + destruct K as [_ [_ [_ [P M]]]]. exact (agrees _ _ _ _ B P M eq_refl).
      + exact C.
      + unfold live. rewrite (anchor_shape s t f g F T). split;[|exact R].
        exact (Variables.saved _ _ _ _ _ _ _ L I K).
    - constructor;[|now apply PageInstruction.retained|now split|exact T].
      unfold Variables.indexed in I. split;[now intros|].
      intros a D. apply Snapshot.distinct. right. unfold VariableClock.slot,anchor in *. lia.
  Qed.
  Lemma global_types {H} p (st:store_record H) j ty k g v :
    globals p st -> global_at p st j ty k g -> typeof v=tg_t ty ->
    globals p (Variables.replace st k g v).
  Proof.
    intros A [U [V [W [M Y]]]] T i d L.
    destruct (A _ _ L) as [b [e [K [G [Z [Q D]]]]]].
    set (g':=Build_global (g_mut g) v).
    pose proof (proj2 (Variables.lookup_set _ _ g' (Variables.present _ _ _ V)) b) as Eq.
    destruct (Nat.eqb_spec b k) as [->|N].
    - assert (e=g) by congruence. subst e. exists k,g'. unfold global_at.
      split;[exact K|]. split;[exact Eq|]. cbn [g' g_val g_mut]. rewrite T,<-W. auto.
    - exists b,e. split;[exact K|]. split;[exact (eq_trans Eq G)|]. auto.
  Qed.
  Lemma global {H} p (st:store_record H) m s f base t j ty k g v :
    active p st m s f base -> Pop.context s t -> global_at p st j ty k g ->
    typeof v=tg_t ty -> is_mut ty=true ->
    let out:=VariableClock.updated true s m (N.of_nat j) v in
    let st':=Variables.replace st k g v in
    active p st' out t f base /\ stable st st' m out s t f f base.
  Proof.
    intros [[A B C D] S I L] K G T R out st'.
    pose proof (global_types _ _ _ _ _ _ _ C G T) as U.
    destruct G as [X [Y [_ [_ Q]]]]. split.
    - constructor.
      + constructor.
        * intros r a W. unfold out,VariableClock.updated,ObjectPort.written.
          rewrite Snapshot.distinct;[now apply A|]. left. change (5<>r). unfold static in W. lia.
        * exact (Variables.global_update _ _ _ _ _ _ _ _ B (proj2 (Q R)) X Y).
        * exact U.
        * intro E. destruct (D E) as [i [ids [mem [J [V M]]]]].
          exists i,ids,mem. split;[assumption|]. split;[assumption|].
          exact (memory_equal m out mem M eq_refl (fun _=>eq_refl)).
      + destruct K as [_ [_ [_ [P M]]]]. exact (agrees _ _ _ _ S P M eq_refl).
      + exact I.
      + apply (live_frame _ _ _ _ _ _ L (VariableClock.height _ _ K)). reflexivity.
    - constructor;[now split|now apply PageInstruction.retained|now split|reflexivity].
  Qed.
End Effects.
