(* SPDX-License-Identifier: Apache-2.0 *)
(* Compare the unbounded end address with the actual dual carry test.
   The second addition can wrap at 2^33. The first carry remains live. *)
From WAFER Require Export Cycle.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Mirror Words.
Module Addresses.
  Local Open Scope N_scope.
  Module M := Logic.MemoryUnit.
  Lemma or_flag b c : N.lor (flag b) (flag c) = flag (b || c).
  Proof. now destruct b,c. Qed.
  Lemma and_flag b c : N.land (flag b) (flag c) = flag (b && c).
  Proof. now destruct b,c. Qed.
  Lemma is_flag n (x:signal n) v s p :
    compute (Logic.is x v) s p = flag (compute x s p =? clip n v).
  Proof. reflexivity. Qed.
  Lemma any n (x:signal n) vs s p :
    compute (Logic.among x vs) s p =
    flag (existsb (fun v=> compute x s p =? clip n v) vs).
  Proof.
    induction vs as [|v vs IH]; [reflexivity|].
    change (N.lor (compute (Logic.is x v) s p) (compute (Logic.among x vs) s p) =
      flag ((compute x s p =? clip n v) || existsb (fun v=> compute x s p =? clip n v) vs)).
    now rewrite IH,is_flag,or_flag.
  Qed.
  Definition last op :=
    if existsb (N.eqb op) [44;45;48;49;58;60] then 0 else
    if existsb (N.eqb op) [46;47;50;51;59;61] then 1 else
    if existsb (N.eqb op) [40;42;52;53;54;56;62] then 3 else 7.
  Lemma mux_run n c (a b:signal n) s p :
    compute (mux c a b) s p =
    if truth (compute c s p) then compute a s p else compute b s p.
  Proof. reflexivity. Qed.
  Lemma size s p : compute M.last s p = last (s Op).
  Proof.
    unfold M.last,Logic.opcodes. rewrite !mux_run,!any,!truth_flag.
    reflexivity.
  Qed.
  Lemma last_bound op : last op <= 7.
  Proof. unfold last. destruct (existsb _ _); [lia|]. destruct (existsb _ _); [lia|].
    destruct (existsb _ _); lia.
  Qed.
  Definition base (s:file) := clip 32 (s Data).
  Definition offset (s:file) := if s State =? number Grow then s Pages else s Aux.
  Lemma effective s p :
    compute M.effective s p = clip 33 (base s + offset s).
  Proof.
    change (clip 33 (0*modulus 32 + field 0 32 (s Data) +
       (0*modulus 32 + (if truth (flag (s State =? number Grow)) then
                        0*modulus 17 + s Pages else s Aux))) =
       clip 33 (base s + offset s)).
    unfold field,base,offset. rewrite truth_flag,!N.mul_0_l,!N.add_0_l.
    change (modulus 0) with 1. now rewrite N.div_1_r.
  Qed.
  Lemma final s p :
    compute M.last_address s p =
      clip 33 (compute M.effective s p + last (s Op)).
  Proof.
    change (clip 33 (compute M.effective s p + compute M.last s p) =
            clip 33 (compute M.effective s p + last (s Op))).
    now rewrite size.
  Qed.
  Definition high x := field 32 1 x.
  Definition page x := field 16 17 x.
  Definition test_range a z pages :=
    truth (N.lor (N.lor (high a) (high z)) (flag (negb (page z <? pages)))).
  Lemma test s p :
    truth (compute M.outside s p) =
      test_range (compute M.effective s p) (compute M.last_address s p) (s Pages).
  Proof. reflexivity. Qed.
  Lemma high1 a : a < 8589934592 -> high a = flag (4294967296 <=? a).
  Proof.
    intro A. change ((a / 4294967296) mod 2 = flag (4294967296 <=? a)).
    destruct (N.leb_spec 4294967296 a) as [L|L].
    - assert (H:a/4294967296 = 1).
      { symmetry. apply N.div_unique with (a-4294967296); lia. }
      now rewrite H.
    - now rewrite N.div_small by lia.
  Qed.
  Lemma low_page a : a < 8589934592 -> page a = a / 65536.
  Proof.
    intro A. change ((a / 65536) mod 131072 = a / 65536).
    apply N.mod_small. apply N.Div0.div_lt_upper_bound. exact A.
  Qed.
  Lemma bound n v : clip n v < modulus n.
  Proof. unfold clip. apply N.mod_lt,nz. Qed.
  Lemma at_end a n pages :
    a < 8589934592 -> n <= 7 -> pages <= 65536 ->
    test_range a (clip 33 (a + n)) pages = true <-> pages*65536 <= a + n.
  Proof.
    intros A L P. unfold test_range.
    assert (B:clip 33 (a + n)<8589934592) by exact (bound 33 (a + n)).
    rewrite (high1 _ A),(high1 _ B),!or_flag,truth_flag.
    destruct (N.leb_spec 4294967296 a) as [E|E].
    - cbn [orb]. lia.
    - assert (F:clip 33 (a+n) = a+n).
      { apply N.mod_small. change (a+n < 8589934592). lia. }
      rewrite F,low_page by lia. cbn [orb].
      rewrite orb_true_iff,N.leb_le,negb_true_iff,N.ltb_ge.
      split.
      + intros [H|H]; [lia|].
        rewrite N.mul_comm. eapply N.le_trans.
        * apply N.mul_le_mono_l. exact H.
        * apply N.Div0.mul_div_le.
      + intro G. right. apply N.div_le_lower_bound; [lia|now rewrite N.mul_comm].
  Qed.
  Definition end_byte s := base s + s Aux + last (s Op).
  Theorem outside s p :
    s State = number Access -> s Aux < 2^32 -> s Pages <= 65536 ->
    (truth (compute M.outside s p) = true <-> s Pages*65536 <= end_byte s).
  Proof.
    intros S A P. rewrite test,final,effective. unfold offset. rewrite S.
    change (number Access =? number Grow) with false. cbn beta iota.
    assert (B:base s<4294967296) by exact (bound 32 (s Data)).
    change (s Aux < 4294967296) in A.
    assert (E:base s + s Aux < 8589934592) by lia.
    assert (K:clip 33 (base s+s Aux) = base s + s Aux) by (apply N.mod_small;exact E).
    rewrite K. apply at_end; auto. apply last_bound.
  Qed.
  Lemma engine_access s p r :
    s State = number Access ->
    Cycle.engine s p r = run M.access s p r (s r).
  Proof.
    intro H. rewrite Cycle.engine_case,H. reflexivity.
  Qed.
  Lemma store s p :
    compute M.store s p = flag (negb (s Op <? 54)).
  Proof. reflexivity. Qed.
  Theorem rejected s p :
    Cycle.normal s -> p RstN = 1 ->
    s State = number Access -> s Aux < 2^32 -> s Pages <= 65536 ->
    s Pages*65536 <= end_byte s ->
    Clock.next s p State = number Halt /\ Clock.next s p Status = 5 /\
    Clock.next s p Address = s Address /\ Clock.next s p Data = s Data.
  Proof.
    intros N R S A P B. apply (proj2 (outside _ p S A P)) in B.
    assert (K:s State <> 17) by (rewrite S;discriminate).
    repeat split; rewrite (Cycle.run_idle s p _ N K R) by reflexivity; rewrite (engine_access _ _ _ S);
      unfold M.access; rewrite (Cycle.if_yes _ _ _ _ _ _ _ B); reflexivity.
  Qed.
  Lemma unchanged c r (v:signal (width r)) s p k d :
    r <> k -> run (Logic.when_ c (put r v)) s p k d = d.
  Proof.
    intro H. unfold Logic.when_. rewrite Cycle.if_run.
    destruct (truth _); [|reflexivity].
    change ((if reg_eq_dec r k then compute v s p else d) = d).
    now destruct (reg_eq_dec r k).
  Qed.
  Theorem authorized s p :
    Cycle.normal s -> p RstN = 1 ->
    s State = number Access -> s Aux < 2^32 -> s Pages <= 65536 ->
    end_byte s < s Pages*65536 ->
    let next := Clock.next s p in
    let wr := negb (s Op <? 54) in
    next State = number Head /\ next Address = base s + s Aux /\
    next Header = flag wr * 128 + last (s Op)*16 + 4 /\
    next Resume = (if wr then number Fetch else number Load) /\
    (wr = true -> next Data = s Y).
  Proof.
    intros N R S A P L next wr.
    assert (K:s State <> 17) by (rewrite S;discriminate).
    assert (B:truth (compute M.outside s p) = false).
    { apply not_true_iff_false. rewrite (outside _ _ S A P). lia. }
    assert (T:forall r, observation r = false ->
      next r = Cycle.clear_done r (run (Logic.Bus.launch M.store Mem (Logic.bits_lo 32 M.effective)
               M.last Logic.y (mux M.store (Logic.encoded Fetch) (Logic.encoded Load))) s p r (s r))).
    { intros r O. unfold next. rewrite (Cycle.run_idle _ _ _ N K R O),(engine_access _ _ _ S).
      unfold M.access. now rewrite (Cycle.if_no _ _ _ _ _ _ _ B). }
    split; [rewrite (T State eq_refl);reflexivity|].
    split.
    - rewrite (T Address eq_refl).
      change (run (Logic.when_ M.store (put Data Logic.y)) s p Address (field 0 32 (compute M.effective s p)) = base s + s Aux).
      rewrite unchanged by discriminate.
      rewrite effective. unfold offset. rewrite S.
      change (number Access =? number Grow) with false. cbn beta iota.
      unfold field,clip. change (modulus 0) with 1. rewrite N.div_1_r.
      unfold end_byte in L. change (modulus 33) with 8589934592.
      change (modulus 32) with 4294967296. rewrite (N.mod_small (base s + s Aux) 8589934592) by lia. apply N.mod_small;lia.
    - split.
      + rewrite (T Header eq_refl).
        change (run (Logic.when_ M.store (put Data Logic.y)) s p Header (compute M.store s p*128 + (compute M.last s p*16 + 4)) =
                flag wr*128 + last (s Op)*16 + 4).
        rewrite unchanged by discriminate. unfold wr. rewrite store,size. lia.
      + split.
        * rewrite (T Resume eq_refl).
          change ((if truth (compute M.store s p) then 3 else 27) =
             (if wr then number Fetch else number Load)).
          now rewrite store,truth_flag.
        * intro W. rewrite (T Data eq_refl).
          change ((if truth (compute M.store s p) then s Y else s Data) = s Y).
          unfold wr in W. now rewrite store,truth_flag,W.
  Qed.
  Definition total (s:file) := base s + s Pages.
  Definition too_large s := (65536 <? total s) || (s MaxPages <? total s).
  Lemma extend s p :
    s State = number Grow -> s Pages <= 65536 ->
    compute M.effective s p = total s.
  Proof.
    intros S P. rewrite effective. unfold offset. rewrite S,N.eqb_refl.
    apply N.mod_small. change (base s + s Pages < 8589934592).
    pose proof (bound 32 (s Data)) as B. change (base s < 4294967296) in B. lia.
  Qed.
  Lemma decide s p r :
    s State = number Grow -> s Pages <= 65536 ->
    Cycle.engine s p r =
    if too_large s then run (Logic.Bus.push (lit 64 0xffffffff)) s p r (s r)
    else run (Logic.seqp [put Y (Logic.pad 47 (rd Pages)); put Pages (Logic.bits_lo 17 M.effective);
             Logic.Bus.write Boot (lit 32 1) 3 (Logic.pad 31 M.effective) Grown]) s p r (s r).
  Proof.
    intros S P. rewrite Cycle.engine_case,S.
    change (run (if Cycle.bus (number Grow) then Logic.Bus.advance else Cycle.controller (number Grow))
            s p r (s r)) with (run M.grow s p r (s r)).
    unfold M.grow. rewrite Cycle.if_run.
    change (truth (compute (bor (cmp false cGt M.effective (lit 33 65536))
             (cmp false cGt M.effective (Logic.pad 16 (rd MaxPages)))) s p)) with
        (truth (N.lor (flag (65536 <? compute M.effective s p))
                  (flag (s MaxPages <? compute M.effective s p)))).
    now rewrite or_flag,truth_flag,(extend s p S P).
  Qed.
  Lemma too_large_iff s : too_large s = true <->
    65536 < total s \/ s MaxPages < total s.
  Proof. unfold too_large. now rewrite orb_true_iff,!N.ltb_lt. Qed.
  Theorem grow_ok s p :
    Cycle.normal s -> p RstN = 1 -> s State = number Grow -> s Pages <= 65536 ->
    total s <= 65536 -> total s <= s MaxPages ->
    let next:=Clock.next s p in
    next State = number Head /\ next Address = 1 /\ next Header = 176 /\
    next Resume = number Grown /\ next Data = total s /\
    next Pages = total s /\ next Y = s Pages.
  Proof.
    intros N R S P A B nxt.
    assert (K:s State <> 17) by (rewrite S;discriminate).
    assert (L:too_large s = false) by (apply not_true_iff_false;rewrite too_large_iff; lia).
    unfold nxt. repeat split; rewrite (Cycle.run_idle s p _ N K R) by reflexivity;
      rewrite (decide _ _ _ S P),L; try reflexivity.
    - change (compute M.effective s p = total s). now apply extend.
    - change (field 0 17 (compute M.effective s p) = total s). rewrite (extend _ _ S P).
      change ((total s/1) mod 131072 = total s).
      rewrite N.div_1_r. apply N.mod_small. lia.
  Qed.
  Lemma push_step s p v r :
    s SP <> 65535 ->
    run (Logic.Bus.push v) s p r (s r) =
    run (both (Logic.Bus.write Values (Logic.pad 16 Logic.Bus.sp) 7 v Fetch)
              (put SP (Logic.inc Logic.Bus.sp))) s p r (s r).
  Proof.
    intro F. unfold Logic.Bus.push. rewrite Cycle.if_run.
    change (truth (compute (Logic.full Logic.Bus.sp) s p)) with (truth (flag (s SP =? 65535))).
    now rewrite truth_flag,(proj2 (N.eqb_neq _ _) F).
  Qed.
  Theorem grow_failed s p :
    Cycle.normal s -> p RstN = 1 -> s State = number Grow -> s Pages <= 65536 ->
    (65536 < total s \/ s MaxPages < total s) -> s SP < 65535 ->
    let nxt:=Clock.next s p in
    nxt State = number Head /\ nxt Address = s SP /\ nxt Header = 242 /\
    nxt Resume = number Fetch /\ nxt Data = 4294967295 /\
    nxt Pages = s Pages /\ nxt SP = s SP + 1.
  Proof.
    intros N R S P A B nxt. apply too_large_iff in A.
    assert (K:s State <> 17) by (rewrite S;discriminate).
    assert (F:s SP <> 65535) by lia.
    unfold nxt. repeat split; rewrite (Cycle.run_idle s p _ N K R) by reflexivity;
      rewrite (decide _ _ _ S P),A; rewrite (push_step _ _ _ _ F); try reflexivity.
    change ((s SP + 1) mod 65536 = s SP + 1). apply N.mod_small. lia.
  Qed.
End Addresses.
