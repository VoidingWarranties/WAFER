(* SPDX-License-Identifier: Apache-2.0 *)
(* The CPU resets before every invocation. Only the entry field of the
   static image can change. Table length, code, descriptors, signatures
   and the block map must agree across the switch. *)
From Sable Require Export Deploy.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module Rearm.
  Local Open Scope N_scope.
  Record same p q : Prop := {
    code:rom q=rom p;
    mask:mut q=mut p;
    identity:inst q=inst p;
    context:declarations q=declarations p;
    rows:forall r j,6<=r<=9 -> Snapshot.get (image q) r j=Snapshot.get (image p) r j;
    size:forall n,CallPrefix.mailbox (image p) n -> CallPrefix.mailbox (image q) n
  }.
  Section Change.
    Context {p q:program} (E:same p q).
    Lemma marker a op ty c d alt :
      Zones.header p a op ty c d alt -> Zones.header q a op ty c d alt.
    Proof.
      intros [A B]. split;[exact A|]. unfold BlockStart.map_entry.
      now rewrite (rows _ _ E) by lia.
    Qed.
    Lemma cursor a : Zones.valid p a -> Zones.valid q a.
    Proof. unfold Zones.valid. now rewrite (code _ _ E). Qed.
    Lemma sequence a es z : Zones.sequence p a es z -> Zones.sequence q a es z.
    Proof.
      intro H. induction H.
      - apply Zones.empty. now apply cursor.
      - eapply Zones.next;[now apply cursor|eassumption|eassumption].
      - eapply Zones.nest;[now apply cursor|apply marker;eassumption|eassumption..].
      - eapply Zones.test;[now apply cursor|apply marker;eassumption|eassumption..].
    Qed.
    Lemma descriptor i d : FrameClock.provided (image p) i d -> FrameClock.provided (image q) i d.
    Proof. unfold FrameClock.provided. now rewrite (rows _ _ E) by lia. Qed.
    Lemma body i ps r ts es d a z :
      Procedures.body p i ps r ts es d a z ->
      Procedures.body q i ps r ts es d a z.
    Proof.
      intros [H A R T L Y G K V]. constructor;try assumption;
        [now apply descriptor|now apply sequence|].
      unfold Procedures.environment. rewrite (context _ _ E). exact V.
    Qed.
    Lemma signatures dict : Signatures.types (image p) dict (inst p) ->
      Signatures.types (image q) dict (inst q).
    Proof.
      rewrite (identity _ _ E). intros H i t K. destruct (H _ _ K) as [k [A B]].
      exists k. now rewrite (rows _ _ E) by lia.
    Qed.
    Context {hf:eqtype.Equality.type}.
    Variable st:store_record (eqtype.Equality.sort hf).
    Lemma table dict tab :
      @Signatures.table hf st (Build_frame [] (inst p)) (image p) dict tab ->
      @Signatures.table hf st (Build_frame [] (inst q)) (image q) dict tab.
    Proof.
      rewrite (identity _ _ E). intros [A B C]. constructor;[exact A| |now apply (size _ _ E)].
      intros i [addr|] H; specialize (B _ _ H). all:unfold Signatures.points in *.
      - destruct B as [j [k [cl [X [Y [Z0 [U V]]]]]]].
        exists j,k,cl. now rewrite (rows _ _ E) by lia.
      - destruct B as [k [X Y]]. exists k. now rewrite (rows _ _ E) by lia.
    Qed.
    Lemma linked : @Links.linked hf p st -> @Links.linked hf q st.
    Proof.
      intros [A B C]. constructor.
      - rewrite (context _ _ E),(identity _ _ E). exact A.
      - rewrite (context _ _ E),(identity _ _ E). exact B.
      - rewrite (context _ _ E). intro T0. destruct (C T0) as [dict [tab [U [G V]]]].
        exists dict,tab. split;[exact U|]. split;[now apply signatures|now apply table].
    Qed.
    Theorem dictionary imports :
      @Procedures.prepared hf imports p st -> @Procedures.prepared hf imports q st.
    Proof.
      intros [A B]. constructor;[now apply linked|].
      intros i k ps r cl L H T U. rewrite (identity _ _ E) in H.
      destruct (B _ _ _ _ _ L H T U).
      - eapply Procedures.native;[rewrite (identity _ _ E);eassumption|apply body;eassumption].
      - eapply Procedures.foreign;try eassumption. apply descriptor;eassumption.
    Qed.
  End Change.
  Definition rearm q m args :=
    Snapshot.put (Rows.vector 2 0 (map Linear.raw args) m)
      0 0 (Snapshot.data (image q) 0 0).
  Theorem changed q m args r j : (r<>0 \/ j<>0) -> r<>2 ->
    Snapshot.get (rearm q m args) r j=Snapshot.get m r j.
  Proof.
    intros X Y. unfold rearm. rewrite Snapshot.distinct by lia. now rewrite Rows.skip by lia.
  Qed.
  Lemma entry q m args v : Snapshot.get (image q) 0 0=Some v ->
    Snapshot.get (rearm q m args) 0 0=Some v.
  Proof. intro H. unfold rearm,Snapshot.data. now rewrite H,Snapshot.written. Qed.
  Lemma inputs q m args : NativeCall.arguments (rearm q m args) 0 args.
  Proof.
    intros j v E. unfold rearm. rewrite Snapshot.distinct by lia.
    apply Rows.slot. now rewrite nth_error_map,E.
  Qed.
  Lemma heap {H:Type} (st:store_record H) p q m args v :
    same p q -> Snapshot.get (image q) 0 0=Some v ->
    objects p st m -> objects q st (rearm q m args).
  Proof.
    intros E V [A B C D]. constructor.
    - intros r j [[-> ->]|X].
      + rewrite V. now apply entry.
      + rewrite changed by lia. rewrite (rows _ _ E _ _ X). now apply A;right.
    - rewrite (identity _ _ E). intros j k L. destruct (B _ _ L) as [g [G Y]].
      exists g. split;[exact G|now rewrite changed by lia].
    - unfold World.globals,global_at. now rewrite (identity _ _ E),(mask _ _ E),(context _ _ E).
    - unfold memory_at. rewrite (identity _ _ E),(context _ _ E). intro X.
      destruct (D X) as [j [js [mem [Y [G L]]]]]. exists j,js,mem.
      split;[exact Y|]. split;[exact G|]. eapply memory_equal;[exact L| |intro];apply changed;lia.
  Qed.
  Lemma pc snap i d :
    FrameClock.provided snap i d ->
    exists w,Snapshot.get snap 6 i=Some w /\ Words.field 0 32 w=FrameClock.entry d.
  Proof.
    intros [[P [A L]] H]. exists (FrameClock.encoded d). split;[exact H|].
    exact (proj1 (proj2 (Records.descriptor _ _ _ _ P A L))).
  Qed.
  Section Next.
    Context {hf:eqtype.Equality.type} (imports:bool).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Lemma native p (u st:store) idx addr ps r ts es :
      @Procedures.prepared hf imports p u ->
      @Procedures.prepared hf imports p st -> idx<2^32 ->
      nth_error (inst_funcs (inst p)) (N.to_nat idx)=Some addr ->
      nth_error (s_funcs u) addr=Some (FC_func_native (inst p) (Tf ps (sigs r)) ts es) ->
      nth_error (tc_func_t (declarations p)) (N.to_nat idx)=Some (Tf ps (sigs r)) ->
      exists ts' es',nth_error (s_funcs st) addr=
        Some (FC_func_native (inst p) (Tf ps (sigs r)) ts' es').
    Proof.
      intros U V L J Y X.
      destruct (Procedures.lookup _ _ _ U idx addr ps r _ L J Y eq_refl)
        as [ts0 es0 d a z _ B|fn d _ G];[|congruence].
      destruct (Links.direct _ _ (Procedures.linked _ _ _ V) _ _ _ X)
        as [k [cl [r0 [T [K [Q _]]]]]]. assert (k=addr) by congruence. subst k.
      destruct (Procedures.lookup _ _ _ V idx addr ps r _ L J K Q)
        as [ts1 es1 d1 a1 z1 R _|fn d1 _ _ D _ _ P _];[now exists ts1,es1|].
      destruct B as [Z0 _ _ _ B0 B1 _ _ _].
      destruct (pc _ _ _ Z0) as [w [W X0]], (pc _ _ _ D) as [v [H X1]]. congruence.
    Qed.
    Theorem resume p q (u st:store) m args addr r idx count n top n' top' :
      same p q -> @Initial.ready hf imports q u (image q) args addr r ->
      Launch.header (image q) idx count n top ->
      nth_error (tc_func_t (declarations q)) (N.to_nat idx)=
        Some (Tf (map typeof args) (sigs r)) ->
      @Procedures.prepared hf imports p st -> objects p st m -> Launch.bounds m n' top' ->
      @Initial.ready hf imports q st (rearm q m args) args addr r.
    Proof.
      intros E [U _ _ [i [k [a [b [ts [es [[L0 _ X0 _] [Y K]]]]]]]]]
        [L B X _] T V H [A [C D]].
      assert (i=idx).
      { assert (G:Records.pair i k=Records.pair idx count) by congruence.
        unfold Records.pair in G. lia. }
      subst i. pose proof (dictionary E st imports V) as W.
      destruct (native _ _ _ _ _ _ _ _ _ U W L Y K T) as [ts' [es' F]].
      constructor;[exact W|exact (heap _ _ _ _ _ _ E X H)|apply inputs|].
      exists idx,count,n',top',ts',es'. split;[|now split].
      constructor;[exact L|exact B|now apply entry|].
      split;[exact A|]. split;[exact C|now rewrite changed by lia].
    Qed.
  End Next.
  Section Template.
    Context {hf:eqtype.Equality.type}.
    Variable u:store_record (eqtype.Equality.sort hf).
    Variable i:instance.
    Variable c:t_context.
    Variable xs:list N.
    Variable desc:list N.
    Variable blocks:list Blocks.entry.
    Definition template idx args := Materialize.load u i c xs idx args desc blocks.
    Definition count := Declarations.len (table_data (Materialize.dispatch (s_tables u) i)).
    Lemma index idx args :
      Snapshot.get (image (template idx args)) 0 0=Some (Records.pair idx count).
    Proof. apply Snapshot.written. Qed.
    Lemma identical idx args idx' args' : idx<2^32 -> idx'<2^32 ->
      same (template idx args) (template idx' args').
    Proof.
      intros L H. constructor;try reflexivity.
      - intros r j R. unfold template,Materialize.load. cbn [image]. unfold Rows.pack.
        rewrite !Snapshot.distinct by lia. rewrite !(Rows.skip 2) by lia. reflexivity.
      - intros k [x [P [T V]]]. rewrite index in V. injection V as G.
        unfold Records.pair in G. assert (k=count) by lia. subst k.
        exists idx'. split;[exact H|]. split;[exact T|apply index].
    Qed.
    Lemma active_index imports idx args addr r :
      @Initial.ready hf imports (template idx args) u (image (template idx args)) args addr r ->
      idx<2^32 -> exists k n top,Launch.header (image (template idx args)) idx k n top.
    Proof.
      intros [_ _ _ [x [k [n [top [ts [es [H _]]]]]]]] L.
      pose proof (Launch.table _ _ _ _ _ H) as T. rewrite index in T.
      pose proof (Launch.low _ _ _ _ _ H) as P. injection T as X.
      unfold Records.pair in X. assert (idx=x) by lia. subst x. now exists k,n,top.
    Qed.
  End Template.
  Section Instance.
    Context {hf:eqtype.Equality.type} (imports:bool).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Variables s u:store.
    Variable xs:list N.
    Variable b:Binary.file.
    Variable is:list extern_t.
    Variable vs:list v_ext.
    Hypothesis fits:Deploy.fits imports s xs b is vs.
    Hypothesis deployed:Deploy.deployable imports s xs b is vs u.
    Local Notation at_index:=(Deploy.installed s xs b is vs u).
    Lemma fits_index j args r :
      Deploy.entry (Binary.ast b) is j args r -> N.of_nat j<2^32.
    Proof.
      intro E. destruct (deployed _ _ _ E) as [K _].
      pose proof (Variables.present _ _ _ K) as X.
      pose proof (Descriptors.indices _ _ _ _ (Deploy.addresses _ _ _ _ _ _ fits)) as L.
      change (j<length (inst_funcs (Allocation.fresh s (Binary.ast b) vs)))%nat in X.
      unfold Descriptors.D.len,Records.null in L. lia.
    Qed.
    Theorem again j args r j' args' r' (st:store) m n top :
      Deploy.entry (Binary.ast b) is j args r ->
      Deploy.entry (Binary.ast b) is j' args' r' ->
      let p:=at_index j args in let q:=at_index j' args' in
      @Procedures.prepared hf imports p st -> objects p st m -> Launch.bounds m n top ->
      @Initial.ready hf imports q st (rearm q m args') args' (Deploy.target s b vs j') r'.
    Proof.
      intros E F p q P0 O B. destruct (deployed _ _ _ F) as [_ R].
      pose proof (fits_index _ _ _ E) as L. pose proof (fits_index _ _ _ F) as H.
      assert (A:same p q) by (unfold p,q,Deploy.installed,Descriptors.load;now apply identical).
      assert (V:exists k n' top',Launch.header (image q) (N.of_nat j') k n' top').
      { unfold q,Deploy.installed,Descriptors.load in *. eapply active_index;[exact R|exact H]. }
      destruct V as [k [n' [top' T]]].
      eapply resume;[exact A|exact R|exact T| |exact P0|exact O|exact B].
      rewrite Nat2N.id. exact (proj2 F).
    Qed.
  End Instance.
End Rearm.
