(* SPDX-License-Identifier: Apache-2.0 *)
(* The first instruction-boundary simulation. Decoding a prefix reads
   original code bytes, leaves every store object intact and records
   a checked continuation PC. *)
From Sable Require Export Choice.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Choice.
Module Prefix.
  Local Open Scope N_scope.
  Local Opaque Clock.next step.
  Record ready rom s a : Prop := {
    live:ordinary s;
    state:s State=number Fetch;
    running:s CP<>0;
    cursor:CodePort.located rom s a
  }.
  Record sees rom u x a : Prop := {
    normal:ordinary u;
    decode:u State=number Decode;
    small:x<256;
    data:u Data=x;
    next:CodePort.located rom u a
  }.
  Definition event a x := CodePort.event (Reader.pc a) true x.
  Lemma seen rom mut snap s a x b :
    ready rom s a -> Reader.byte a=Some (x,b) ->
    exists u, Path.moves (Snapshot.closed rom mut) snap Idle s 14 [event a x] snap Idle u /\
      sees rom u x b /\ CodePort.context s u.
  Proof.
    intros [O S R P] E.
    destruct (CodePort.instruction rom mut snap s a x b O S R P E)
      as [A [T [H [V [C G]]]]].
    exists (CodePort.loaded s x). split;[exact A|]. split;[|exact G].
    constructor;[exact T|exact H|exact (proj1 (CodePort.advance _ _ _ _ (proj1 P) E))|exact V|exact C].
  Qed.
  Lemma clock rom u x a k r :
    sees rom u x a -> classify x=k -> observation r=false -> r<>Done ->
    step u r=execute (patch_for k) u pins r.
  Proof.
    intros [O S L <- P] K. apply decoded;assumption.
  Qed.
  Lemma preserve rom u x a k r :
    sees rom u x a -> classify x=k -> observation r=false -> r<>Done ->
    original (patch_for k) r=None -> step u r=u r.
  Proof. intros [O S L <- P] K. apply unchanged;assumption. Qed.
  Lemma observed rom u x a :
    sees rom u x a -> ordinary (step u) /\ step u Op=x.
  Proof.
    intros [O S L <- P]. split;[apply Machine.normal;[exact O|rewrite S;discriminate]|].
    now apply Choice.opcode.
  Qed.
  Lemma immediate rom u x a :
    sees rom u x a -> classify x=Immediate ->
    let s:=step u in
    ordinary s /\ s State=number Leb /\ s Groups=0 /\ s LebReturn=number Dispatch /\
    s Op=x /\ CodePort.located rom s a /\ CodePort.context u s.
  Proof.
    intros V K s. destruct (observed _ _ _ _ V) as [A O].
    split;[exact A|]. split;[unfold s;rewrite (clock _ _ _ _ _ _ V K);try discriminate;reflexivity|].
    split;[unfold s;rewrite (clock _ _ _ _ _ _ V K);try discriminate;reflexivity|].
    split;[unfold s;rewrite (clock _ _ _ _ _ _ V K);try discriminate;reflexivity|].
    split;[exact O|]. split.
    - destruct (next _ _ _ _ V) as [P C]. split;[exact P|].
      rewrite <-C. apply (preserve _ _ _ _ _ _ V K);try discriminate;reflexivity.
    - intros r R. apply (preserve _ _ _ _ _ _ V K);destruct r;try discriminate;reflexivity.
  Qed.

  Definition cost (es:list Peripheral.event) := (14*length es+26)%nat.
  Theorem decoded_integer rom mut snap s a x b z c :
    ready rom s a -> Reader.byte a=Some (x,b) ->
    classify x=Immediate -> LebRun.reads x b=Some (z,c) ->
    exists es t, LebRun.stream b c es /\
      Path.moves (Snapshot.closed rom mut) snap Idle s (cost es) (event a x::es) snap Idle t /\
      ordinary t /\ t State=number Dispatch /\ t Op=x /\
      t Y=LebDigits.repr (2^64) z /\ t Aux=LebDigits.repr (2^32) z /\
      CodePort.located rom t c /\ CodePort.context s t.
  Proof.
    intros O R K E. destruct (seen rom mut snap s a x b O R) as [u [A [V G]]].
    destruct (immediate _ _ _ _ V K) as [T [H [B0 [J [P [C F]]]]]].
    rewrite <-P in E.
    destruct (LebRun.decode rom mut snap _ b c z T H B0 C E)
      as [es [t [X [Y0 [M [D0 [D1 [W [I [Q Z]]]]]]]]]].
    exists es,t. split;[exact X|]. split.
    - replace (cost es) with (14+(1+(14*length es+11)))%nat by (unfold cost;lia).
      exact (Path.compose A (Path.compose
        (pulse _ _ _ _ (decode _ _ _ _ V) eq_refl ltac:(discriminate)) Y0)).
    - rewrite J in Z. split;[exact M|]. split;[now rewrite D0|].
      split;[now rewrite D1|]. split;[exact Q|]. split;[exact Z|].
      split;[exact I|]. exact (CodePort.trans _ _ _ G (CodePort.trans _ _ _ F W)).
  Qed.
  Lemma u32 a n b :
    Reader.u32 a=Some (n,b) ->
    Reader.leb false 32 a=Some (Z.of_N n,b) /\ n<2^32 /\
    LebDigits.repr (2^32) (Z.of_N n)=n.
  Proof.
    unfold Reader.u32,Reader.bind.
    destruct (Reader.leb false 32 a) as [[z c]|] eqn:E;[|discriminate].
    intro D. inversion D;subst. pose proof (Reader.leb_width _ _ _ _ _ E) as [_ [_ L]].
    change (((0 <=? z) && (z <? 4294967296))%Z=true) in L.
    rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in L.
    rewrite Z2N.id by lia. split;[reflexivity|]. split;[lia|].
    rewrite <- (Z2N.id z ltac:(lia)) at 1. apply LebDigits.repr_nat;lia.
  Qed.
End Prefix.
