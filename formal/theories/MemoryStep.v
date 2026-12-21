(* SPDX-License-Identifier: Apache-2.0 *)
(* Local instruction refinements. These use WasmCert's actual reduction
   relation with arbitrary host state, store, current frame and alignment. *)
From WAFER Require Export MemoryPort.
From Wasm Require Export opsem.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Payload MemoryPort.
Module MemoryStep.
  Local Open Scope N_scope.
  Definition const v := AI_basic (BI_const v).
  Definition load_code k l a off :=
    [const (VAL_int32 k); AI_basic (BI_load (ty l) (packed l) a off)].
  Definition store_code k v op a off :=
    [const (VAL_int32 k);const v;AI_basic (BI_store (kind op) (pack op) a off)].

  Section Machine.
    Context {hf:eqtype.Equality.type} (h:host hf)
      (hs:eqtype.Equality.sort (host_state h))
      (st:store_record (eqtype.Equality.sort hf)) (f:frame) (i:nat)
      (m:memory) (snap:Snapshot.store).
    Hypotheses (index:@smem_ind hf st (f_inst f) = Some i)
               (entry:nth_error (s_mems st) i = Some m)
               (image:Linear.represents snap m).
    Definition replace_mem m' := @upd_s_mem hf st (seq.set_nth m' (s_mems st) i m').
    Definition step ins st' out := @reduce hf h hs st f ins hs st' f out.
    Lemma read_semantics k l a off bs :
      load m (target k) off (bytes l) = Some bs ->
      step (load_code k l a off) st [const (wasm_deserialise (extend l bs) (ty l))].
    Proof.
      unfold load_code,extend,bytes,step,const,target. destruct (packed l) as [[tp sign]|];intro R.
      - eapply r_load_packed_success; [exact index|exact entry|]. unfold load_packed.
        now rewrite R.
      - eapply r_load_success; [exact index|exact entry|exact R].
    Qed.
    Lemma bad_read_semantics k l a off :
      load m (target k) off (bytes l) = None ->
      step (load_code k l a off) st [AI_trap].
    Proof.
      unfold load_code,bytes,step,const,target. destruct (packed l) as [[tp sign]|];intro R.
      - eapply r_load_packed_failure; [exact index|exact entry|]. unfold load_packed.
        now rewrite R.
      - eapply r_load_failure; [exact index|exact entry|exact R].
    Qed.
    Lemma write_semantics k v op a off m' :
      typeof v = kind op ->
      store m (target k) off (operations.bits v) (count op) = Some m' ->
      step (store_code k v op a off) (replace_mem m') [].
    Proof.
      intros T. assert (B: types_agree (kind op) v = true).
      { rewrite <-T. destruct v;reflexivity. }
      unfold store_code,count,step,const,target,replace_mem. destruct (pack op);intro W.
      - eapply r_store_packed_success; [exact B|exact index|exact entry|exact W].
      - eapply r_store_success; [exact B|exact index|exact entry|exact W].
    Qed.
    Lemma bad_write_semantics k v op a off :
      typeof v = kind op ->
      store m (target k) off (operations.bits v) (count op) = None ->
      step (store_code k v op a off) st [AI_trap].
    Proof.
      intros T. assert (B:types_agree (kind op) v = true).
      { rewrite <-T. destruct v;reflexivity. }
      unfold store_code,count,step,const,target. destruct (pack op);intro W.
      - eapply r_store_packed_failure; [exact B|exact index|exact entry|exact W].
      - eapply r_store_failure; [exact B|exact index|exact entry|exact W].
    Qed.

    Theorem reading_step s p k l a off :
      active s p snap k off (opcode l) ->
      let addr:=target k + off in
      if (addr + N.of_nat (bytes l) <=? Snapshot.pages snap*65536) then
        exists v w, typeof v=ty l /\
          step (load_code k l a off) st [const v] /\
          request s p false addr (bytes l) /\
          (forall code, Snapshot.fetch code snap (command addr (bytes l)) = Some w) /\
          (forall t q, Cycle.normal t -> q RstN = 1 -> t State = number Load ->
             t SP < 65535 -> t Op = opcode l -> t Data = w ->
             LoadWord.pushes t q (Linear.raw v))
      else step (load_code k l a off) st [AI_trap] /\ trapped s p.
    Proof.
      intros A addr.
      destruct (width_load l) as [W O].
      pose proof (check _ _ _ _ _ _ _ A W (Linear.capped _ _ image)) as D.
      cbv zeta in D. fold addr in D. rewrite O in D.
      destruct (_ <=? _) eqn:E.
      - pose proof (proj1 (N.leb_le _ _) E) as B.
        destruct (Linear.load_ok snap m (target k) off (bytes l) image B) as [bs [G [L V]]].
        exists (wasm_deserialise (extend l bs) (ty l)), (word bs).
        split;[destruct (ty l);reflexivity|]. split; [now apply read_semantics|]. split;[exact (proj1 D B)|]. split.
        + intro code.
          change ((if Snapshot.memory_ok snap addr (bytes l) then
                     Some (Snapshot.gather snap addr (bytes l)) else None) = Some (word bs)).
          unfold Snapshot.memory_ok,word. rewrite E,V,N2Z.id. reflexivity.
        + intros. apply LoadWord.result;assumption.
      - apply N.leb_gt in E. split; [apply bad_read_semantics;exact (Linear.load_bad _ _ _ _ _ image E)|].
        exact (proj2 D E).
    Qed.

    (* Narrow stores actually send the low bytes over the pins. *)
    Lemma scatter_low n a s v :
      Snapshot.scatter s a n (Transactions.unpack (Wire.le n v)) =
        Snapshot.scatter s a n v.
    Proof.
      revert a s v. induction n as [|n IH];intros a s v;[reflexivity|].
      cbn [Wire.le Transactions.unpack]. rewrite N.shiftr_div_pow2.
      change (N.land v 255) with (N.land v (N.ones 8)). rewrite N.land_ones.
      change (2^8) with 256. cbn [Snapshot.scatter].
      set (x:=Transactions.unpack (Wire.le n (v/256))).
      assert (L:v mod 256<256) by (apply N.mod_lt;discriminate).
      assert (E:v mod 256 + 256*x=256*x+v mod 256) by ring.
      rewrite <-(N.mod_unique _ _ _ _ L E),<-(N.div_unique _ _ _ _ L E).
      exact (IH _ _ _).
    Qed.
    Theorem writing_step s p k op a off v :
      active s p snap k off (code op) -> typeof v = kind op -> s Y = Linear.raw v ->
      let addr:=target k+off in let n:=count op in
      if (addr+N.of_nat n <=? Snapshot.pages snap*65536) then
        exists m' snap',
          step (store_code k v op a off) (replace_mem m') [] /\
          request s p true addr n /\
          (forall mutable, Snapshot.change mutable snap (command addr n)
             (Transactions.unpack (Wire.le n (Clock.next s p Data))) = Some snap') /\
          Linear.represents snap' m'
      else step (store_code k v op a off) st [AI_trap] /\ trapped s p.
    Proof.
      intros A T V addr n. destruct (width_store op) as [W [O K]].
      pose proof (check _ _ _ _ _ _ _ A W (Linear.capped _ _ image)) as D.
      cbv zeta in D. fold addr n in D. rewrite O in D.
      destruct (_ <=? _) eqn:E.
      - pose proof (proj1 (N.leb_le _ _) E) as B. rewrite <-T in K.
        destruct (Linear.store_ok snap m (target k) off n v image B K) as [m' [R P]].
        pose proof (proj1 D B) as Q.
        exists m',(Snapshot.scatter snap addr n (Linear.raw v)).
        split; [now apply write_semantics|]. split; [exact Q|]. split; [|exact P].
        intro mutable. destruct Q as [_ [_ [_ [_ G]]]]. rewrite (G eq_refl),V.
        cbn [Snapshot.change command Peripheral.region Peripheral.address Peripheral.size].
        unfold Snapshot.memory_ok. now rewrite E,scatter_low.
      - apply N.leb_gt in E. split;[apply bad_write_semantics;[exact T|]|exact (proj2 D E)].
        exact (Linear.store_bad _ _ _ _ _ _ image E).
    Qed.

    Definition page_value n :=
      VAL_int32 (Wasm_int.int_of_Z i32m (Z.of_nat (ssrnat.nat_of_bin n))).
    Lemma nat_pages n : ssrnat.nat_of_bin n = N.to_nat n.
    Proof.
      induction n as [|n IH] using N.peano_ind; [reflexivity|].
      rewrite N2Nat.inj_succ,<-IH. destruct n; [reflexivity|].
      apply ssrnat.nat_of_succ_pos.
    Qed.
    Lemma page_bits n : n <= 65536 -> Linear.raw (page_value n) = n.
    Proof.
      intro B. unfold page_value. rewrite nat_pages,N_nat_Z.
      change (Z.to_N (Wasm_int.Int32.unsigned (Wasm_int.Int32.repr (Z.of_N n))) = n).
      rewrite Wasm_int.Int32.unsigned_repr;[apply N2Z.id|].
      change (0 <= Z.of_N n <= 4294967295)%Z. lia.
    Qed.
    Definition growth k := [const (VAL_int32 k);AI_basic BI_grow_memory].
    Theorem grow_step s p k :
      Cycle.normal s -> p RstN = 1 -> s State = number Grow ->
      Addresses.base s = target k -> s Pages = Snapshot.pages snap ->
      s MaxPages = Snapshot.limit snap -> s SP < 65535 ->
      let n:=Snapshot.pages snap+target k in
      let next:=Clock.next s p in
      if (n <=? 65536) && (n <=? Snapshot.limit snap) then
        exists m' snap' v, typeof v=T_i32 /\
          step (growth k) (replace_mem m') [const v] /\
          next State = number Head /\ next Header = 176 /\ next Address = 1 /\
          next Resume = number Grown /\ next Data = n /\ next Pages = n /\
          next Y = Linear.raw v /\
          Snapshot.change [] snap Linear.growth n = Some snap' /\
          Linear.represents snap' m' /\
          (forall i, Snapshot.data snap' 4 i = Snapshot.data snap 4 i) /\
          (forall i, Snapshot.pages snap*65536 <= i -> Snapshot.data snap' 4 i = 0)
      else step (growth k) st [const (VAL_int32 int32_minus_one)] /\
           mem_grow m (target k) = None /\ next Pages = s Pages /\
           LoadWord.pushes s p (Linear.raw (VAL_int32 int32_minus_one)).
    Proof.
      intros N R S B P M F n next.
      pose proof (Linear.capped _ _ image) as C.
      pose proof (Linear.size _ _ image) as X.
      assert (E:Addresses.total s=n) by (unfold Addresses.total,n;lia).
      destruct (_ && _) eqn:T.
      - rewrite andb_true_iff,!N.leb_le in T. destruct T as [K J].
        destruct (Linear.grows _ _ (target k) image K J) as [snap' [m' [G [W [V [_ [A Z]]]]]]].
        exists m',snap',(page_value (Snapshot.pages snap)). split;[reflexivity|]. split.
        + exact (@r_grow_memory_success hf h st i f m _ m' k hs index entry X G).
        + rewrite page_bits by exact C. pose proof (Addresses.grow_ok _ _ N R S
            ltac:(lia) ltac:(lia) ltac:(lia)) as Y. cbv zeta in Y. rewrite E,P in Y.
          fold next in Y. tauto.
      - rewrite andb_false_iff,!N.leb_gt in T. split.
        + exact (@r_grow_memory_failure hf h i f m _ st k hs index entry X).
        + split;[exact (Linear.grows_failed _ _ _ image T)|].
          pose proof (Addresses.grow_failed _ _ N R S ltac:(lia) ltac:(lia) F) as Y.
          cbv zeta in Y. unfold LoadWord.pushes,next.
          change (Linear.raw (VAL_int32 int32_minus_one)) with 4294967295. tauto.
    Qed.

    Lemma push_result s p v :
      Cycle.normal s -> p RstN = 1 -> s State <> 17 -> s SP < 65535 ->
      (forall r, Cycle.engine s p r = run (Logic.Bus.push v) s p r (s r)) ->
      LoadWord.pushes s p (compute v s p).
    Proof.
      intros N R K F T. assert (U:s SP <> 65535) by lia.
      unfold LoadWord.pushes. repeat split;rewrite (Cycle.run_idle s p _ N K R) by reflexivity;
        rewrite T,(Addresses.push_step _ _ _ _ U); try reflexivity.
      change ((s SP+1) mod 65536 = s SP+1). apply N.mod_small. lia.
    Qed.
    Theorem size_step s p :
      Cycle.normal s -> p RstN = 1 -> s State = number Reserved -> s Op = 63 ->
      Words.field 0 8 (s Data) = 0 -> s SP < 65535 -> s Pages = Snapshot.pages snap ->
      exists v, typeof v=T_i32 /\ step [AI_basic BI_current_memory] st [const v] /\
                LoadWord.pushes s p (Linear.raw v).
    Proof.
      intros N R S O Z F P. exists (page_value (Snapshot.pages snap)). split;[reflexivity|]. split.
      - exact (@r_current_memory hf h i f m _ st hs index entry (Linear.size _ _ image)).
      - rewrite (page_bits _ (Linear.capped _ _ image)),<-P.
        change (LoadWord.pushes s p (compute (Logic.pad 47 (rd Pages)) s p)).
        apply push_result; auto;[rewrite S;discriminate|]. intro r.
        rewrite Cycle.engine_case,S.
        change (run Logic.DecodeUnit.reserved s p r (s r) =
          run (Logic.Bus.push (Logic.pad 47 (rd Pages))) s p r (s r)).
        unfold Logic.DecodeUnit.reserved.
        rewrite Cycle.if_run. change (Words.truth (compute (Logic.nonzero Logic.Bus.byte) s p))
          with (Words.truth (Words.flag (negb (Words.field 0 8 (s Data) =? 0)))).
        rewrite Z. cbn [Words.truth Words.flag N.eqb negb].
        rewrite Cycle.if_run. change (Words.truth (compute (Logic.opcode 17) s p))
          with (Words.truth (Words.flag (s Op =? 17))).
        rewrite O. cbn [Words.truth Words.flag N.eqb Pos.eqb negb].
        rewrite Cycle.if_run. change (Words.truth (compute (Logic.opcode 63) s p))
          with (Words.truth (Words.flag (s Op =? 63))). now rewrite O.
    Qed.
    Theorem grown_step s p :
      Cycle.normal s -> p RstN = 1 -> s State = number Grown -> s SP < 65535 ->
      LoadWord.pushes s p (s Y).
    Proof.
      intros N R S F. change (LoadWord.pushes s p (compute Logic.y s p)).
      apply push_result; auto;[rewrite S;discriminate|]. intro r.
      rewrite Cycle.engine_case,S. reflexivity.
    Qed.
  End Machine.
End MemoryStep.
