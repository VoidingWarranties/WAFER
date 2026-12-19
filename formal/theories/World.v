(* SPDX-License-Identifier: Apache-2.0 *)
(* Coherence of the page registers, live activation and object space.
   Static regions are shared by all activations of one instance. *)
From Sable Require Export PageInstruction Variables StackTypes.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror PhysicalState Machine Retire.
Module World.
  Local Open Scope N_scope.
  Record program := Program {
    rom:list N;
    mut:list N;
    inst:instance;
    declarations:t_context;
    image:Snapshot.store
  }.
  Definition environment p f labels ret :=
    let C:=declarations p in
    Build_t_context (tc_types_t C) (tc_func_t C) (tc_global C) (tc_table C) (tc_memory C)
      (map typeof (f_locs f)) labels (Some ret).
  (* Host replies in space 10 may change between instruction boundaries. *)
  Definition static r a := (r=0 /\ a=0) \/ 6<=r<=9.
  Definition immutable p m :=
    forall r a,static r a -> Snapshot.get m r a=Snapshot.get (image p) r a.
  Definition sync (s:file) m :=
    s Pages=Snapshot.pages m /\ s MaxPages=Snapshot.limit m.
  Definition anchor (s:file) f := s FP + N.of_nat (length (f_locs f)).
  Definition live m s f base := Variables.locals m s (anchor s f) f /\ anchor s f<=base.
  Definition shape f g := map typeof (f_locs g)=map typeof (f_locs f).
  Definition preserved m out (s:file) f base :=
    (forall j,Snapshot.get out 3 j=Snapshot.get m 3 j) /\
    (forall j,j < s FP \/ anchor s f<=j<base -> Snapshot.get out 2 j=Snapshot.get m 2 j).
  Section Objects.
    Context {H:Type}.
    Local Notation store:=(store_record H).
    Definition functions (st st':store) :=
      s_funcs st'=s_funcs st /\ s_tables st'=s_tables st.
    Definition global_at p (st:store) j ty k g :=
      nth_error (inst_globs (inst p)) j=Some k /\
      nth_error (s_globals st) k=Some g /\
      typeof (g_val g)=tg_t ty /\ g_mut g=tg_mut ty /\
      (is_mut ty=true -> In (N.of_nat j) (mut p) /\ Variables.unique (inst p) j k).
    Definition globals p (st:store) :=
      forall j ty,nth_error (tc_global (declarations p)) j=Some ty ->
        exists k g,global_at p st j ty k g.
    Definition memory_at p (st:store) m :=
      tc_memory (declarations p)<>[] -> exists i ids mem,
        inst_memory (inst p)=i::ids /\ nth_error (s_mems st) i=Some mem /\ Linear.represents m mem.
    Record objects p (st:store) m : Prop := {
      layout:immutable p m;
      global_slots:Variables.globals m st (inst p);
      global_types:globals p st;
      memory_slots:memory_at p st m
    }.
    Record active p (st:store) m s f base : Prop := {
      coherent:objects p st m;
      limits:sync s m;
      module_id:f_inst f=inst p;
      locals:live m s f base
    }.
    Record stable (st st':store) m out s t f g base : Prop := {
      records:preserved m out s f base;
      registers:PageInstruction.same s t;
      dictionary:functions st st';
      types:shape f g
    }.
  End Objects.
  Lemma anchor_shape (s t:file) f g :
    t FP=s FP -> shape f g -> anchor t g=anchor s f.
  Proof.
    intros H K. unfold shape in K. apply (f_equal (@length _)) in K.
    rewrite !map_length in K. unfold anchor. now rewrite H,K.
  Qed.
  Lemma live_frame m out s t f base :
    live m s f base -> t FP=s FP ->
    (forall a,a<base -> Snapshot.get out 2 a=Snapshot.get m 2 a) ->
    live out t f base.
  Proof.
    intros [[B R] L] H K. unfold live,Variables.locals,anchor in *.
    rewrite H. split;[split;[reflexivity|]|assumption].
    intros j v G. pose proof (Variables.present _ _ _ G) as X.
    unfold Variables.indexed in X. rewrite K by lia. now apply R.
  Qed.

  Definition scratch m out :=
    forall r a,r<>2 -> r<>3 -> Snapshot.get out r a=Snapshot.get m r a.
  Lemma scratch_refl m : scratch m m.
  Proof. now intros r a. Qed.
  Lemma scratch_write m r a v : r=2 \/ r=3 -> scratch m (Snapshot.put m r a v).
  Proof. intros R t b A B. apply Snapshot.distinct. lia. Qed.
  Lemma scratch_join m x out : scratch m x -> scratch x out -> scratch m out.
  Proof. intros P Q r a A B. now rewrite Q,P. Qed.
  Lemma page_info m out : Snapshot.get out 0 1=Snapshot.get m 0 1 ->
    Snapshot.pages out=Snapshot.pages m /\ Snapshot.limit out=Snapshot.limit m.
  Proof. unfold Snapshot.pages,Snapshot.limit,Snapshot.page_info,Snapshot.data. now intros ->. Qed.
  Lemma memory_equal m out mem : Linear.represents m mem ->
    Snapshot.get out 0 1=Snapshot.get m 0 1 ->
    (forall j,Snapshot.get out 4 j=Snapshot.get m 4 j) -> Linear.represents out mem.
  Proof.
    intros [[A B C] D E F] G I. destruct (page_info _ _ G) as [P L].
    constructor.
    - constructor;[exact A|now rewrite P|]. intros j. rewrite C. unfold Snapshot.data. now rewrite I.
    - now rewrite L.
    - now rewrite P.
    - now rewrite P,L.
  Qed.
  Lemma agrees m out (s t:file) :
    sync s m -> t Pages=s Pages -> t MaxPages=s MaxPages ->
    Snapshot.get out 0 1=Snapshot.get m 0 1 -> sync t out.
  Proof.
    intros [A B] P L G. destruct (page_info _ _ G) as [C D]. unfold sync. now rewrite P,L,C,D.
  Qed.
  Lemma old m out s f base : live m s f base -> Operands.intact m out base ->
    preserved m out s f base.
  Proof.
    intros [_ L] H. unfold anchor in *. split;intros;apply H;lia.
  Qed.
  Lemma stable_base {H} (st:store_record H) s t m out f base :
    live m s f base -> Pop.context s t -> Operands.intact m out base ->
    stable st st m out s t f f base.
  Proof.
    intros L P I. constructor;[now apply old|now apply PageInstruction.retained|now split|reflexivity].
  Qed.
  Lemma objects_scratch {H} p (st:store_record H) m out :
    objects p st m -> scratch m out -> objects p st out.
  Proof.
    intros [A B C D] K. constructor.
    - intros r a R. rewrite K by (unfold static in *;lia). now apply A.
    - intros j k E. destruct (B _ _ E) as [g [G V]]. exists g. split;[exact G|].
      now rewrite K by discriminate.
    - exact C.
    - intro M. destruct (D M) as [j [ids [mem [U [V W]]]]].
      exists j,ids,mem. split;[exact U|]. split;[exact V|]. eapply memory_equal;[exact W| |intro];
        apply K;discriminate.
  Qed.
  Lemma active_objects {H} p (st:store_record H) m out s t f base :
    active p st m s f base -> Pop.context s t -> Operands.intact m out base ->
    objects p st out -> active p st out t f base.
  Proof.
    intros [A B C D] [P [F [L [J V]]]] K W. constructor;[exact W| |exact C|].
    - apply (agrees m out s t B J V). apply K;lia.
    - apply (live_frame _ _ _ _ _ _ D F). intros. apply K;lia.
  Qed.
  Lemma active_push {H} p (st:store_record H) m out s t f base :
    active p st m s f base -> Pop.context s t -> Operands.intact m out base ->
    scratch m out -> active p st out t f base /\ stable st st m out s t f f base.
  Proof.
    intros A P I S. split;[apply (active_objects _ _ _ _ _ _ _ _ A P I);
      exact (objects_scratch _ _ _ _ (coherent _ _ _ _ _ _ A) S)|].
    exact (stable_base st _ _ _ _ _ _ (locals _ _ _ _ _ _ A) P I).
  Qed.
End World.
