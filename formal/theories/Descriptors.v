(* SPDX-License-Identifier: Apache-2.0 *)
(* Function rows are indexed by module function index, in contrast to
   closures, which are addressed in the global Wasm store. *)
From WAFER Require Export Materialize.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module Descriptors.
  Local Open Scope N_scope.
  Module C:=Catalog.
  Module D:=Declarations.
  Module F:=FrameClock.
  Module A:=Allocation.
  Module B0:=Binary.
  Module T:=ModuleTypes.
  Module M:=Materialize.
  Module R:=Rows.
  Module P:=Procedures.
  Definition params t := let '(Tf ps _):=t in ps.
  Definition short t := D.len (params t)<65536.
  Definition returns t := negb (Nat.eqb (length (Mvp.codomain t)) 0).
  Definition guest (b:D.function) t :=
    F.Desc (D.entry b) (D.len (params t)) (D.total (D.locals b)) (returns t).
  Definition service t := F.Desc 0 (D.len (params t)) 0 (returns t).
  Definition rows b is fts:=
    map (fun t=>F.encoded (service t)) (ext_t_funcs is) ++
    map (fun w=>F.encoded (guest (fst w) (snd w))) (combine (B0.bodies b) fts).
  Lemma returned ps r : returns (Tf ps (sigs r))=BlockStart.result r.
  Proof. destruct r; reflexivity. Qed.
  Lemma zipped {A B} (xs:list A) (ys:list B) j x y :
    nth_error xs j=Some x -> nth_error ys j=Some y ->
    nth_error (combine xs ys) j=Some (x,y).
  Proof.
    revert xs ys. induction j;intros [|a xs] [|b ys] E F;try discriminate.
    - cbn [nth_error] in E,F. inversion E;inversion F;subst. reflexivity.
    - exact (IHj _ _ E F).
  Qed.
  Lemma second {A B} (xs:list A) (ys:list B) j x y :
    nth_error (combine xs ys) j=Some (x,y) -> nth_error ys j=Some y.
  Proof.
    revert xs ys. induction j;intros [|a xs] [|b ys] E;try discriminate.
    - inversion E;reflexivity.
    - exact (IHj _ _ E).
  Qed.
  Lemma entry b j f :
    nth_error (mod_funcs (B0.ast b)) j=Some f ->
    exists k x,nth_error (B0.bodies b) j=Some x /\ f=D.declaration (k,x).
  Proof.
    cbn [B0.ast mod_funcs]. rewrite nth_error_map.
    destruct (nth_error (combine _ _) _) as [[k x]|] eqn:E;[|discriminate].
    intro H;inversion H;subst. exists k,x. split;[eapply second;exact E|reflexivity].
  Qed.
  Lemma seq_index base n j k : nth_error (List.seq base n) j=Some k ->
    (j<n)%nat /\ k=(base+j)%nat.
  Proof.
    intro H. pose proof (Variables.present _ _ _ H) as U.
    unfold Variables.indexed in U. rewrite seq_length in U.
    pose proof (@nth_error_nth _ _ _ _ 0%nat H) as X. rewrite seq_nth in X by assumption. auto.
  Qed.
  Lemma imported c xs ts :
    Forall2 (fun x t=>module_import_typing c (imp_desc x) t=true) xs ts ->
    incl (ext_t_funcs ts) (tc_types_t c).
  Proof.
    intro H. induction H as [|x t xs ts G U IH];[intros u []|].
    destruct t;try exact IH. intros u [E|I];[|now apply IH]. subst u.
    destruct (imp_desc x) as [j| | |];try discriminate.
    apply andb_true_iff in G as [_ J]. destruct (nth_error (tc_types_t c) j) eqn:K;
      [|discriminate]. apply C.same_type in J. subst. now apply nth_error_In in K.
  Qed.
  Lemma member c fs ts :
    Forall2 (module_func_typing c) fs ts -> incl ts (tc_types_t c).
  Proof.
    intro H. induction H as [|[[j] ls es] [ps rs] fs ts [H [K _]] U IH];[intros u []|].
    intros u [E|I];[|now apply IH]. subst u.
    apply C.same_type in K. rewrite <-K. apply nth_In. exact (ssrbool.elimT ssrnat.ltP H).
  Qed.
  Lemma body_type c f t :
    module_func_typing c f t ->
    let '(Mk_typeidx k):=modfunc_type f in nth k (tc_types_t c) (Tf [] [])=t.
  Proof.
    destruct f as [[i] ts es],t as [ps rs]. intros [_ [E _]]. now apply C.same_type.
  Qed.
  Lemma typed p b k idx ps r :
    module_func_typing (declarations p) (D.declaration (k,b)) (Tf ps (sigs r)) ->
    D.placed (rom p) b -> Mvp.fits 32767 b -> short (Tf ps (sigs r)) ->
    Snapshot.get (image p) 6 idx=Some (F.encoded (guest b (Tf ps (sigs r)))) ->
    Forall (Blocks.mapped (image p)) (snd (D.code b)) ->
    exists a z,P.body p idx ps r (D.expand (D.locals b)) (fst (D.code b))
      (guest b (Tf ps (sigs r))) a z.
  Proof.
    intros [_ [_ T0]] [a [z [G [E [U [X [Y _]]]]]]] L H V J.
    exists a,z. constructor.
    - split;[|exact V]. split.
      + change (D.entry b<2^32). rewrite <-E.
        pose proof (CodePort.limit _ _ G). pose proof (CodePort.size_ok _ _ G). lia.
      + split;[exact H|]. change (D.total (D.locals b)<32768).
        unfold Mvp.fits in L. lia.
    - reflexivity.
    - exact (returned ps r).
    - symmetry. apply D.local_count.
    - exact (eq_sym E).
    - exact U.
    - exact (Blocks.ready _ _ _ _ _ X G J).
    - exact Y.
    - exact T0.
  Qed.
  Section Image.
    Context {hf:eqtype.Equality.type}.
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Definition load (s:store) i idx args rom b is fts:=
      M.load s i (T.env (B0.ast b) is fts) rom idx args (rows b is fts) (B0.maps b).
    Definition services imports (s:store) vs :=
      forall k cl,In k (C.functions vs) -> nth_error (s_funcs s) k=Some cl ->
        imports=true /\ exists fn,cl=FC_func_host (@cl_type hf cl) fn.
    Lemma no_services imports (s:store) : services imports s [].
    Proof. intros k cl []. Qed.
    Record capacity b is fts i : Prop := {
      types:D.len (inst_types i)<2^32;
      indices:D.len (inst_funcs i)<=Records.null;
      args:Forall short (ext_t_funcs is++fts);
      locals:Mvp.space 32767 b
    }.
    Lemma foreign imports (s u:store) vs i idx vs0 rom b is fts j addr ps r cl :
      services imports s vs ->
      Forall2 (C.entry (s_funcs s) (@C.func hf)) (C.functions vs) (ext_t_funcs is) ->
      Forall short (ext_t_funcs is) ->
      nth_error (C.functions vs) j=Some addr ->
      nth_error (s_funcs s) addr=Some cl ->
      nth_error (s_funcs u) addr=Some cl ->
      @cl_type hf cl=Tf ps (sigs r) ->
      @P.mapped hf imports (load u i idx vs0 rom b is fts) u (N.of_nat j) addr ps r.
    Proof.
      intros W H L J E G V.
      destruct (C.left _ _ _ _ _ H J) as [t [Y [f [Z K0]]]].
      assert (f=cl) by congruence. subst f. unfold C.func in K0. subst t. rewrite V in Y.
      destruct (W _ _ (nth_error_In _ _ J) E) as [I [fn Q]].
      rewrite V in Q. rewrite Q in G.
      refine (P.foreign _ _ _ _ _ _ _ fn (service (Tf ps (sigs r))) I G _ _ _ _ _).
      - split.
        + split;[reflexivity|]. split;[exact (proj1 (Forall_forall _ _) L _ (nth_error_In _ _ Y))|reflexivity].
        + apply R.descriptor. cbn [M.view R.descriptors]. unfold rows.
          rewrite nth_error_app1.
          * now rewrite nth_error_map,Y.
          * rewrite map_length. apply nth_error_Some. congruence.
      - reflexivity.
      - apply returned.
      - reflexivity.
      - reflexivity.
    Qed.
    Lemma local imports (s u:store) vs i idx vs0 rom b is fts j addr ps r cl :
      B0.source rom b -> D.len rom<2^32 ->
      Mvp.space 32767 b -> Forall short fts ->
      T.declared (B0.ast b) is fts ->
      inst_types i=mod_types (B0.ast b) ->
      length (C.functions vs)=length (ext_t_funcs is) ->
      s_funcs u=s_funcs s++map (A.native i) (mod_funcs (B0.ast b)) ->
      (length (C.functions vs)<=j)%nat ->
      nth_error (List.seq (length (s_funcs s)) (length (mod_funcs (B0.ast b))))
        (j-length (C.functions vs))=Some addr ->
      nth_error (s_funcs u) addr=Some cl ->
      @cl_type hf cl=Tf ps (sigs r) ->
      @P.mapped hf imports (load u i idx vs0 rom b is fts) u (N.of_nat j) addr ps r.
    Proof.
      intros E H L V T0 Q Y F0 J K X B1. destruct (seq_index _ _ _ _ K) as [U ->].
      set (n:=(j-length (C.functions vs))%nat) in *.
      rewrite F0,A.later,nth_error_map in X.
      destruct (nth_error (mod_funcs (B0.ast b)) n) as [f|] eqn:O;[|discriminate].
      cbn [option_map] in X. injection X as <-.
      destruct (C.left _ _ _ _ _ T0 O) as [t [W R0]].
      pose proof (@StoreShape.typed_native hf i (T.env (B0.ast b) is fts) f t Q R0) as C0.
      unfold C.func in C0. rewrite B1 in C0. subst t.
      destruct (entry _ _ _ O) as [k [x [D0 Z0]]]. subst f.
      pose proof (nth_error_In _ _ D0) as G.
      destruct (B0.layout _ _ H E) as [_ [A0 B2]].
      set (p:=load u i idx vs0 rom b is fts).
      assert (S0:Snapshot.get (image p) 6 (N.of_nat j)=Some (F.encoded (guest x (Tf ps (sigs r))))).
      { apply R.descriptor. cbn [M.view R.descriptors]. unfold rows.
        rewrite nth_error_app2 by (rewrite map_length;lia).
        rewrite map_length,<-Y,nth_error_map. fold n. rewrite (zipped _ _ _ _ _ D0 W). reflexivity. }
      assert (S1:Forall (Blocks.mapped (image p)) (snd (D.code x))).
      { apply Forall_forall. intros z I. apply (proj1 (Forall_forall _ _)
          (R.mapped (M.view u i idx vs0 (rows b is fts) (B0.maps b)) B2)).
        apply in_flat_map. now exists x. }
      destruct (typed p x k _ ps r R0 (proj1 (Forall_forall _ _) A0 _ G)
        (proj1 (Forall_forall _ _) L _ G)
        (proj1 (Forall_forall _ _) V _ (nth_error_In _ _ W)) S0 S1) as [a [z T1]].
      refine (P.native _ _ _ _ _ _ _ _ _ _ _ _ _ T1).
      rewrite F0,A.later,nth_error_map,O. cbn [option_map].
      cbn [A.native D.declaration modfunc_type cl_type fst snd] in B1.
      cbn [A.native D.declaration modfunc_type modfunc_locals modfunc_body fst snd].
      rewrite B1. reflexivity.
    Qed.
    Theorem dictionary imports (s u:store) vs idx vs0 rom b is fts :
      let m:=B0.ast b in let i:=A.fresh s m vs in
      B0.source rom b -> D.len rom<2^32 -> capacity b is fts i ->
      services imports s vs ->
      T.declared m is fts -> Forall2 (external_typing hf s) vs is ->
      s_funcs u=s_funcs s++map (A.native i) (mod_funcs m) ->
      let p:=load u i idx vs0 rom b is fts in
      @Links.linked hf p u -> @P.prepared hf imports p u.
    Proof.
      intros m i E H [_ _ V L] S0 T0 I X p Q. rewrite Forall_app in V. destruct V as [V W].
      destruct (C.components _ _ _ I) as [G _].
      pose proof (Forall2_length G) as Y.
      constructor;[exact Q|]. intros n addr ps r cl _ J Z U.
      change (nth_error (C.functions vs++List.seq (length (s_funcs s)) (length (mod_funcs m)))
        (N.to_nat n)=Some addr) in J.
      replace n with (N.of_nat (N.to_nat n)) by apply N2Nat.id.
      destruct (lt_dec (N.to_nat n) (length (C.functions vs))) as [J0|J0].
      - rewrite nth_error_app1 in J by assumption.
        destruct (C.left _ _ _ _ _ G J) as [t [K [f [F0 D0]]]].
        assert (f=cl).
        { pose proof (A.earlier (map (A.native i) (mod_funcs m)) _ _ _ F0) as A0.
          rewrite <-X in A0. congruence. }
        subst f. exact (foreign _ _ _ _ i _ _ rom b _ _ _ _ _ _ _ S0 G V J F0 Z U).
      - rewrite nth_error_app2 in J by lia.
        exact (local _ s u vs i idx vs0 rom b is fts (N.to_nat n) addr ps r cl E H L W T0 eq_refl Y X ltac:(lia) J Z U).
    Qed.
  End Image.
End Descriptors.
