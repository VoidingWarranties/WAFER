(* SPDX-License-Identifier: Apache-2.0 *)
(* The same right shifter pads both signed and unsigned values. The
   return state can also request that a branch-table index be retained. *)
From WAFER Require Export LebStep.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine LebDigits LebStep.
Module LebExtend.
  Local Open Scope N_scope.
  Local Opaque Clock.next step.
  Definition negative s := signed (s Op) && sign s.
  Definition pad := Logic.fill 7
    (band (Logic.opcodes [65;66]) (Logic.atbit 5 (rd HighGroup))).
  Lemma sign_bit s : compute pad s pins=extension (negative s).
  Proof.
    change ((if truth (N.land (N.lor (flag (s Op =? 65)) (N.lor (flag (s Op =? 66)) 0))
                          (field 5 1 (s HighGroup))) then 127 else 0)=
      extension (negative s)).
    assert (H:field 5 1 (s HighGroup)=flag (sign s)).
    { apply BusStep.one. exact (Addresses.bound 1 (s HighGroup/modulus 5)). }
    rewrite N.lor_0_r,H,Addresses.or_flag,Addresses.and_flag,truth_flag. reflexivity.
  Qed.
  Lemma padding s r : Cycle.normal s -> s State=number Extend -> s Groups<10 ->
    observation r=false -> r<>Done ->
    step s r=execute (L.shift_group pad) s pins r.
  Proof.
    intros N S G E F.
    rewrite (Machine.op s Extend r N S ltac:(discriminate) eq_refl E F).
    change (execute (Cycle.controller (number Extend)) s pins r) with (execute L.extend s pins r).
    unfold execute,L.extend. rewrite Cycle.if_run.
    change (truth (compute (Logic.is (rd Groups) 10) s pins)) with (truth (flag (s Groups =? 10))).
    now rewrite truth_flag,(proj2 (N.eqb_neq _ _) (N.lt_neq _ _ G)).
  Qed.
  Lemma padded s :
    ordinary s -> s State=number Extend -> s Groups<10 ->
    let t:=step s in
    ordinary t /\ t State=number Extend /\ stable s t /\ t PC=s PC /\
    t Groups=s Groups+1 /\ acc t=shift (acc s) (extension (negative s)) /\
    negative t=negative s.
  Proof.
    intros O S G t. pose proof (proj2 O) as N.
    assert (E:forall r,observation r=false -> r<>Done ->
      t r=execute (L.shift_group pad) s pins r) by (intros;now apply padding).
    assert (B:compute pad s pins<128) by
      (rewrite sign_bit;destruct (negative s);compute;reflexivity).
    assert (J:t HighGroup=high (compute pad s pins) /\ t Y=low s (compute pad s pins)).
    { split;rewrite E;try discriminate;reflexivity. }
    destruct (joined s t _ (proj1 O) B (proj1 J) (proj2 J)) as [W H].
    rewrite sign_bit in W,H.
    assert (OP:t Op=s Op) by (rewrite E;try discriminate;reflexivity).
    split;[exact (normal _ O ltac:(rewrite S;discriminate))|].
    split;[rewrite <-S,E;try discriminate;reflexivity|].
    split.
    - constructor;[context_of Extend O S|exact OP|static O S|rewrite E;try discriminate;reflexivity].
    - split;[static O S|]. split.
      + rewrite E by (try discriminate;reflexivity).
        change ((s Groups+1) mod 16=s Groups+1). apply N.mod_small. lia.
      + split;[exact W|]. unfold negative. rewrite OP,H.
        unfold negative. now destruct (signed (s Op)),(sign s).
  Qed.

  Section Path.
    Context {M:Type} (io:port M) (m:M).
    Theorem run n s : ordinary s -> s State=number Extend -> s Groups+N.of_nat n=10 ->
      exists t, Path.moves io m Idle s n [] m Idle t /\
        ordinary t /\ t State=number Extend /\ stable s t /\ t PC=s PC /\
        t Groups=10 /\ acc t=result (N.of_nat n) (upper (negative s)) (acc s).
    Proof.
      revert s. induction n as [|n IH];intros s O S0 G.
      - exists s. split;[exact Path.empty|]. split;[exact O|]. split;[exact S0|].
        split;[constructor;try reflexivity;apply CodePort.refl|]. split;[reflexivity|].
        change (s Groups+0=10) in G. split;[lia|]. symmetry. apply no_bits.
      - rewrite Nat2N.inj_succ in G. destruct (padded s O S0 ltac:(lia))
          as [P [S [T [C [V [D U]]]]]].
        destruct (IH (step s) P S ltac:(lia)) as [t [A [B [H [X [K [J Y0]]]]]]].
        exists t. split;[exact (Path.compose (pulse _ _ _ _ S0 eq_refl ltac:(discriminate)) A)|].
        split;[exact B|]. split;[exact H|]. split;[exact (trans _ _ _ T X)|].
        split;[now rewrite K|]. split;[exact J|].
        rewrite Y0,U,D,fill by lia. now rewrite Nat2N.inj_succ,N.add_1_r.
    Qed.
  End Path.
  Definition stash s := if s LebReturn =? number CaseIndex then s Aux else clip 32 (s Y).
  Lemma exit s :
    ordinary s -> s State=number Extend -> s Groups=10 ->
    let t:=step s in
    ordinary t /\ t State=s LebReturn /\ CodePort.context s t /\ t PC=s PC /\
    t Op=s Op /\ t Y=s Y /\ t Aux=stash s.
  Proof.
    intros O S G t.
    assert (E:forall r,observation r=false -> r<>Done ->
      t r=execute (both (Logic.when_ (nes (rd LebReturn) (Logic.encoded CaseIndex))
          (put Aux (Logic.bits_lo 32 Logic.y))) (put State (rd LebReturn))) s pins r).
    { intros r A B. unfold t.
      rewrite (Machine.op s Extend r (proj2 O) S ltac:(discriminate) eq_refl A B).
      change (execute (Cycle.controller (number Extend)) s pins r) with (execute L.extend s pins r).
      unfold execute,L.extend. rewrite Cycle.if_run.
      change (truth (compute (Logic.is (rd Groups) 10) s pins)) with (truth (flag (s Groups =? 10))).
      now rewrite G. }
    split;[exact (normal _ O ltac:(rewrite S;discriminate))|].
    split;[rewrite E;try discriminate;reflexivity|].
    split;[context_of Extend O S|]. split;[static O S|]. split;[static O S|]. split.
    - rewrite E by (try discriminate;reflexivity).
      change ((if truth (compute (nes (rd LebReturn) (Logic.encoded CaseIndex)) s pins)
               then s Y else s Y)=s Y). now destruct (truth _).
    - rewrite E by (try discriminate;reflexivity).
      change ((if truth (flag (negb (s LebReturn =? number CaseIndex))) then
        field 0 32 (s Y) else s Aux)=stash s).
      unfold stash,field. change (modulus 0) with 1. rewrite N.div_1_r,truth_flag.
      now destruct (s LebReturn =? number CaseIndex).
  Qed.
End LebExtend.
