(* SPDX-License-Identifier: Apache-2.0 *)
(* Reflect the priority order of signal switches. The lookup uses the
   literal widths in the Kôika source, including narrow matching keys. *)
From Sable Require Export Prefix.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine.
Module Dispatch.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition pick {T} n x (rows:list (N*T)) (d:T) :=
    fold_right (fun row tail=>if x =? clip n (fst row) then snd row else tail) d rows.
  Lemma switch n (a:signal n) rows d s p r x :
    run (Logic.switch a rows d) s p r x=run (pick n (compute a s p) rows d) s p r x.
  Proof.
    induction rows as [|[v b] tl IH];[reflexivity|].
    cbn [Logic.switch pick fold_right fst snd]. rewrite Cycle.if_run,Addresses.is_flag,truth_flag.
    destruct (_ =? _);[reflexivity|exact IH].
  Qed.
  Lemma cases n m (a:signal n) rows (d:signal m) s p :
    compute (Logic.cases a rows d) s p=compute (pick n (compute a s p) rows d) s p.
  Proof.
    induction rows as [|[v b] tl IH];[reflexivity|].
    cbn [Logic.cases pick fold_right fst snd].
    change ((if truth (compute (Logic.is a v) s p) then compute b s p else compute (Logic.cases a tl d) s p) =
      compute (if compute a s p =? clip n v then b else pick n (compute a s p) tl d) s p).
    rewrite Addresses.is_flag,truth_flag. destruct (_ =? _);[reflexivity|exact IH].
  Qed.
  Definition target (x:N) : patch.
  Proof.
    let e:=eval unfold Logic.DecodeUnit.decoded in Logic.DecodeUnit.decoded in
    lazymatch e with Logic.switch _ ?rows ?d=>exact (pick 8 x rows d) end.
  Defined.
  Lemma engine s r :
    s State=number States.Dispatch -> Cycle.engine s pins r=execute (target (s Op)) s pins r.
  Proof.
    intro S. rewrite Cycle.engine_case,S.
    change (run Logic.DecodeUnit.decoded s pins r (s r)=execute (target (s Op)) s pins r).
    unfold Logic.DecodeUnit.decoded. now rewrite switch.
  Qed.
  Lemma select s x r :
    ordinary s -> s State=number States.Dispatch -> s Op=x ->
    observation r=false -> r<>Done ->
    step s r=execute (target x) s pins r.
  Proof.
    intros O S X E A. rewrite read_step by exact E.
    rewrite (Cycle.run_idle s pins r (proj2 O) ltac:(rewrite S;discriminate) eq_refl E),
      (engine _ _ S),X. unfold Cycle.clear_done. destruct (reg_eq_dec Done r);congruence.
  Qed.

  Definition access x := 40<=x<=62.
  Lemma miss {A} n x (rows:list(N*A)) d :
    Forall (fun row=>x<>clip n (fst row)) rows -> pick n x rows d=d.
  Proof.
    intro M. induction M;[reflexivity|]. cbn [pick fold_right].
    rewrite (proj2 (N.eqb_neq _ _) H). exact IHM.
  Qed.
  Lemma request x : access x -> target x=Logic.DecodeUnit.leb_start LoadAddr.
  Proof.
    intro H. unfold access in H. unfold target. apply miss.
    repeat constructor;cbn [fst];match goal with |- x <> clip 8 ?n => change (x<>n);lia end.
  Qed.

  Lemma classification x :
    access x -> Choice.classify x=Choice.Immediate /\
      LebRun.reads x=Reader.leb false 32.
  Proof.
    unfold access. intro H.
    unfold Choice.classify,LebRun.reads,LebRun.bits,LebDigits.signed,Choice.inside.
    repeat match goal with
    | |- context [x =? ?a] => rewrite (proj2 (N.eqb_neq x a) ltac:(lia))
    end.
    rewrite (proj2 (N.ltb_ge x 40) ltac:(lia)),(proj2 (N.ltb_ge 62 x) ltac:(lia)),
      (proj2 (N.ltb_lt 4 x) ltac:(lia)).
    now destruct (Choice.member x _),(x <? 2).
  Qed.
  Lemma offset s :
    ordinary s -> s State=number States.Dispatch -> access (s Op) ->
    let t:=step s in
    ordinary t /\ t State=number Leb /\ t Groups=0 /\ t LebReturn=number LoadAddr /\
    t Op=s Op /\ t PC=s PC /\ CodePort.context s t.
  Proof.
    intros O S A t.
    assert (F:forall r, observation r=false -> r<>Done ->
      t r=execute (Logic.DecodeUnit.leb_start LoadAddr) s pins r).
    { intros r E D. unfold t. rewrite (select _ _ _ O S eq_refl E D). now rewrite request. }
    split;[exact (normal _ O ltac:(rewrite S;discriminate))|].
    unfold CodePort.context. repeat split;[| | | | |intros r R;destruct r;try discriminate];
      rewrite F;try discriminate;reflexivity.
  Qed.
  Theorem memory_arguments rom mut snap s a x b c d al off :
    Prefix.ready rom s a -> Reader.byte a=Some (x,b) -> access x ->
    Reader.u32 b=Some (al,c) -> Reader.u32 c=Some (off,d) ->
    exists es fs t, LebRun.stream b c es /\ LebRun.stream c d fs /\
      Path.moves (Snapshot.closed rom mut) snap Idle s
        (14*(length es+length fs)+38) (Prefix.event a x::es++fs) snap Idle t /\
      ordinary t /\ t State=number LoadAddr /\ t Op=x /\ t Aux=off /\
      CodePort.located rom t d /\ CodePort.context s t.
  Proof.
    intros P B X A D. destruct (classification _ X) as [K R].
    destruct (Prefix.u32 _ _ _ A) as [A0 _]. destruct (Prefix.u32 _ _ _ D) as [U [_ V]].
    rewrite <-R in A0,U.
    destruct (Prefix.decoded_integer rom mut snap s a x b _ c P B K A0)
      as [es [p [E [T [O [S [Q [_ [_ [H G]]]]]]]]]].
    destruct (offset p O S ltac:(now rewrite Q)) as [I [J [L [M [N [F Z]]]]]].
    assert (C:CodePort.located rom (step p) c) by (split;[exact (proj1 H)|now rewrite F,(proj2 H)]).
    rewrite <-Q,<-N in U.
    destruct (LebRun.decode rom mut snap (step p) c d _ I J L C U)
      as [fs [t [E1 [T1 [O1 [S1 [Q1 [G1 [H1 [_ W]]]]]]]]]].
    exists es,fs,t. split;[exact E|]. split;[exact E1|]. split.
    - replace (14*(length es+length fs)+38)%nat with
        (Prefix.cost es+(1+(14*length fs+11)))%nat by (unfold Prefix.cost;lia).
      exact (Path.compose T (Path.compose (pulse _ _ _ _ S eq_refl ltac:(discriminate)) T1)).
    - split;[exact O1|]. split;[now rewrite S1|]. split;[now rewrite Q1,N|].
      split;[rewrite W,M;exact V|]. split;[exact H1|].
      exact (CodePort.trans _ _ _ G (CodePort.trans _ _ _ Z G1)).
  Qed.
End Dispatch.
