(* SPDX-License-Identifier: Apache-2.0 *)
(* Pin-level correctness for every successfully decoded signed or unsigned
   LEB immediate. Fuel controls the permitted width, not the representation
   length. In particular the proof does not assume minimal encodings. *)
From WAFER Require Export LebExtend.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine LebDigits LebStep.
Module LebRun.
  Local Open Scope N_scope.
  Local Opaque Clock.next step.
  Definition event a v := CodePort.event (Reader.pc a) false v.
  Inductive stream : Reader.cursor -> Reader.cursor -> list Peripheral.event -> Prop :=
    | empty c : stream c c []
    | cons a b c v es : Reader.byte a=Some (v,b) -> stream b c es ->
        stream a c (event a v::es).
  Lemma span a b es : stream a b es ->
    Reader.pc b=Reader.pc a+N.of_nat (length es).
  Proof.
    intro T. induction T;[cbn;lia|].
    assert (C:Reader.pc b=Reader.pc a+1).
    { destruct a as [p [|x l]];[discriminate|]. cbn [Reader.byte Reader.rest] in H.
      destruct (x <? 256);inversion H;cbn [Reader.pc];lia. }
    cbn [length]. rewrite Nat2N.inj_succ. lia.
  Qed.
  Definition continued s x := step (CodePort.loaded s x).
  Definition after s x :=
    if x <? 128 then number Extend else
    if s Groups+1 =? budget (s Op) then number Halt else number Leb.
  Section System.
    Context (rom mut:list N) (snap:Snapshot.store).
    Let io:=Snapshot.closed rom mut.
    Lemma digit s a x b :
      ordinary s -> s State=number Leb -> s Groups<10 ->
      CodePort.located rom s a -> Reader.byte a=Some (x,b) ->
      let t:=continued s x in
      Path.moves io snap Idle s 15 [event a x] snap Idle t /\
      ordinary t /\ t State=after s x /\ stable s t /\ CodePort.located rom t b /\
      t Groups=s Groups+1 /\ acc t=shift (acc s) (clip 7 x) /\
      sign t=neg (clip 7 x).
    Proof.
      intros O S G P R t.
      destruct (CodePort.at_byte rom mut snap s Leb ByteIn a x b O S ltac:(discriminate)
        eq_refl ltac:(discriminate) P R (asks _ (proj2 O) S)) as [A [B [I [V [C F]]]]].
      destruct (arrival s x O S) as [Z [H W]].
      set (u:=CodePort.loaded s x) in *.
      pose proof (proj1 (CodePort.advance _ _ _ _ (proj1 P) R)) as X.
      destruct (shifted _ _ B I V ltac:(lia)) as [Q [E Y0]].
      destruct (byte_preserved _ B I) as [J K].
      split;[exact (Path.compose A (pulse _ _ _ _ I eq_refl ltac:(discriminate)))|].
      split;[exact (normal _ B ltac:(rewrite I;discriminate))|]. split.
      - unfold t,continued. fold u. rewrite (byte_state _ _ (proj2 B) I V X),H,(opcode _ _ Z).
        reflexivity.
      - split;[exact (trans _ _ _ Z J)|]. split;[split;[exact C|now rewrite <-F]|].
        rewrite W in Q. rewrite H in Y0. split;[exact Y0|now split].
    Qed.

    Definition latency s (es:list Peripheral.event) :=
      (14*length es+N.to_nat (10-s Groups))%nat.
    Lemma groups fuel s a b z :
      ordinary s -> s State=number Leb ->
      s Groups+N.of_nat fuel=budget (s Op) -> CodePort.located rom s a ->
      Reader.groups (signed (s Op)) fuel a=Some (z,b) ->
      exists es t, stream a b es /\
        Path.moves io snap Idle s (latency s es) es snap Idle t /\
        ordinary t /\ t State=number Extend /\ t Groups=10 /\
        stable s t /\ CodePort.located rom t b /\
        acc t=result (10-s Groups) z (acc s).
    Proof.
      revert s a b z. induction fuel as [|k IH];intros s a b z O S0 G P U;[discriminate|].
      cbn [Reader.groups] in U. unfold Reader.bind in U.
      destruct (Reader.byte a) as [[x c]|] eqn:R;[|discriminate].
      pose proof (proj1 (CodePort.advance _ _ _ _ (proj1 P) R)) as X.
      rewrite Nat2N.inj_succ in G.
      assert (L:budget (s Op)<=10) by (unfold budget;destruct (_ =? _);lia).
      assert (K:s Groups<10) by lia.
      destruct (digit s a x c O S0 K P R) as [A [T [H [V [C [J [W Y0]]]]]]].
      set (t:=continued s x) in *.
      unfold after in H. pose proof (opcode _ _ V) as E.
      destruct (x <? 128) eqn:M.
      - inversion U;subst z b. apply N.ltb_lt in M.
        set (n:=N.to_nat (10-t Groups)).
        assert (N:N.of_nat n=10-t Groups) by (unfold n;apply N2Nat.id).
        destruct (LebExtend.run io snap n t T H ltac:(lia))
          as [u [D [B [S1 [F [I [Q Z]]]]]]].
        exists [event a x],u. split;[exact (cons _ _ _ _ _ R (empty _))|]. split.
        + replace (latency s [event a x]) with (15+n)%nat by
            (unfold latency;cbn [length];lia). exact (Path.compose A D).
        + split;[exact B|]. split;[exact S1|]. split;[exact Q|].
          split;[exact (trans _ _ _ V F)|]. split.
          * split;[exact (proj1 C)|now rewrite I,(proj2 C)].
          * assert (D0:clip 7 x=x) by (apply N.mod_small;exact M).
            unfold LebExtend.negative in Z. rewrite N,W,Y0,D0,E,last in Z by lia.
            replace (10-t Groups+1) with (10-s Groups) in Z by lia. exact Z.
      - destruct (Reader.groups (signed (s Op)) k c) as [[v d]|] eqn:R0;[|discriminate].
        inversion U;subst z b. apply N.ltb_ge in M.
        pose proof (Reader.groups_length _ _ _ _ _ R0) as D.
        rewrite (proj2 (N.eqb_neq (s Groups+1) (budget (s Op))) ltac:(lia)) in H.
        rewrite <-E in R0. destruct (IH t c d v T H ltac:(rewrite E;lia) C R0)
          as [es [u [D0 [D1 [B [S1 [Q [F [I Z]]]]]]]]].
        exists (event a x::es),u. split;[exact (cons _ _ _ _ _ R D0)|]. split.
        + replace (latency s (event a x::es)) with (15+latency t es)%nat by
            (unfold latency;cbn [length];lia). exact (Path.compose A D1).
        + split;[exact B|]. split;[exact S1|]. split;[exact Q|].
          split;[exact (trans _ _ _ V F)|]. split;[exact I|].
          assert (D2:clip 7 x=x-128).
          { change (x mod 128=x-128). symmetry. apply N.mod_unique with 1;lia. }
          rewrite W,D2,combine in Z by lia.
          replace (10-t Groups+1) with (10-s Groups) in Z by lia. exact Z.
    Qed.

    Definition bits op := if op =? 66 then 64 else 32.
    Definition reads op := Reader.leb (signed op) (bits op).
    Theorem decode s a b z :
      ordinary s -> s State=number Leb -> s Groups=0 ->
      CodePort.located rom s a -> reads (s Op) a=Some (z,b) ->
      exists es t, stream a b es /\
        Path.moves io snap Idle s (14*length es+11) es snap Idle t /\
        ordinary t /\ t State=s LebReturn /\ t Op=s Op /\
        CodePort.context s t /\ CodePort.located rom t b /\
        t Y=repr (2^64) z /\
        t Aux=(if s LebReturn =? number CaseIndex then s Aux else repr (2^32) z).
    Proof.
      intros O S0 G P U. unfold reads,Reader.leb,Reader.bind in U.
      set (n:=N.to_nat ((bits (s Op)+6)/7)) in *.
      destruct (Reader.groups (signed (s Op)) n a) as [[v c]|] eqn:R;[|discriminate].
      unfold Reader.check in U. destruct (Reader.bounded _ _ _);[|discriminate].
      inversion U;subst z b.
      assert (K:s Groups+N.of_nat n=budget (s Op)).
      { rewrite G. unfold n,bits,budget. destruct (s Op =? 66);reflexivity. }
      destruct (groups _ _ _ _ _ O S0 K P R) as [es [u [E [A [B [H [J [V [I Z]]]]]]]]].
      rewrite G in Z. change (10-0) with 10 in Z.
      rewrite (whole _ _ (range _ (proj1 O))) in Z.
      destruct (word _ _ (proj1 B) Z) as [Y0 Y1].
      destruct (LebExtend.exit _ B H J) as [T [W [F [Q [D [X L]]]]]].
      exists es,(step u). split;[exact E|]. split.
      - pose proof (Path.compose A (pulse _ _ _ _ H eq_refl ltac:(discriminate))) as C.
        unfold latency in C. rewrite G,app_nil_r in C.
        replace (14*length es+11)%nat with (14*length es+N.to_nat (10-0)+1)%nat by lia.
        exact C.
      - split;[exact T|]. split;[now rewrite W,(target _ _ V)|].
        split;[now rewrite D,(opcode _ _ V)|]. split.
        + exact (CodePort.trans _ _ _ (preserved _ _ V) F).
        + split;[split;[exact (proj1 I)|now rewrite Q,(proj2 I)]|].
          split;[now rewrite X|]. unfold LebExtend.stash in L.
          now rewrite L,(target _ _ V),(aux _ _ V),Y1.
    Qed.
  End System.
End LebRun.
