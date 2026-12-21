(* SPDX-License-Identifier: Apache-2.0 *)
(* Typed reachability is inherited from Kôika at every physical edge.
   Scheduling facts are derived from the actual write enables. *)
From WAFER Require Export ReadPacket WritePacket.
From Coq Require Import List NArith Lia Bool.
Import ListNotations Processor Mirror Words PhysicalState Peripheral.
Module Machine.
  Local Open Scope N_scope.
  Definition backed (s:file) := exists b, project b = s.
  Definition ordinary (s:file) := backed s /\ Cycle.normal s.
  Definition pins := sampled Closed.idle.
  Definition step (s:file) := tick s Closed.idle.
  Local Opaque tick Clock.next.
  Lemma bound s : backed s -> Cycle.well s.
  Proof. intros [b <-]. apply valid. Qed.
  Lemma typed s p : backed s -> backed (tick s p).
  Proof.
    intros [b <-]. exists (rule_step b p). symmetry. apply PhysicalState.next.
  Qed.
  Lemma remains {M} (io:port M) m l s n es m' l' t :
    Path.moves io m l s n es m' l' t -> backed s -> backed t.
  Proof.
    intro H. induction H;intro T;[exact T|subst;now apply typed|auto].
  Qed.
  Lemma untouched s p a r :
    backed s -> original a r = None ->
    execute a s (sampled p) r = s r.
  Proof.
    intros [b <-] E. rewrite convert,<-Mirror.action. unfold Hardware.value.
    rewrite E. now rewrite get_saved.
  Qed.
  Lemma scheduler s p :
    backed s -> Cycle.engine s (sampled p) NState = s NState.
  Proof.
    intros A. apply untouched;[exact A|reflexivity].
  Qed.
  Local Transparent tick.
  Lemma read_step s r : observation r=false -> step s r = Clock.next s pins r.
  Proof. intro O. unfold step,tick. now rewrite read_clear,O. Qed.
  Lemma normal s :
    ordinary s -> s State <> number Issue -> ordinary (step s).
  Proof.
    intros [B N] I. split;[now apply typed|].
    unfold Cycle.normal. rewrite !read_step by reflexivity.
    rewrite !Cycle.run_idle by (try exact N;try exact I;reflexivity).
    unfold pins. rewrite (scheduler _ _ B). split;[exact (proj1 N)|reflexivity].
  Qed.

  Lemma op s (ph:phase) r :
    Cycle.normal s -> s State=number ph -> number ph<>number Issue ->
    Cycle.bus (number ph)=false -> observation r=false -> r<>Done ->
    step s r = execute (Cycle.controller (number ph)) s pins r.
  Proof.
    intros N H I B O D. rewrite read_step by exact O.
    rewrite (Cycle.run_idle s pins r N ltac:(now rewrite H) eq_refl O),
            Cycle.engine_case,H,B. unfold Cycle.clear_done.
    destruct (reg_eq_dec Done r);[congruence|reflexivity].
  Qed.
  Lemma keep s (ph:phase) r :
    ordinary s -> s State=number ph -> number ph<>number Issue ->
    Cycle.bus (number ph)=false -> observation r=false -> r<>Done ->
    original (Cycle.controller (number ph)) r=None ->
    step s r = s r.
  Proof.
    intros [B N] H I U O D E. rewrite (op s ph r N H I U O D).
    now apply untouched.
  Qed.
  Definition launched (t:file) h a (resume:phase) :=
    t State=number Head /\ t Header=h /\ t Address=a /\ t Resume=number resume.
  Definition fetching h (r:phase) := (field 0 4 h =? 1) && (number r =? number Decode).
  Definition suitable h (r:phase) :=
    Peripheral.legal (field 4 3 h) && (clip 4 h <=? 10) &&
      (negb (fetching h r) || (h =? 1)).
  Definition query h a r :=
    Command (clip 4 h) a (Peripheral.bytes h) (fetching h r).
  Lemma packet t h a r :
    ordinary t -> launched t h a r -> suitable h r=true ->
    Packet.formed t /\ Packet.cmd t = query h a r.
  Proof.
    intros [B N] [S [H [A R]]] E. pose proof (bound _ B) as L.
    unfold suitable in E. rewrite !andb_true_iff in E. destruct E as [[U V] F].
    split.
    - constructor;[exact N|exact S|exact (L Header)|now rewrite H|
        rewrite H;now apply N.leb_le| |exact (L Address)|exact (L Data)].
      unfold BusStep.fetch. rewrite H,R. fold (fetching h r). intro G.
      now rewrite G in F;apply N.eqb_eq.
    - unfold Packet.cmd,BusStep.fetch. now rewrite H,R,A.
  Qed.
  Lemma pulse {M} (io:port M) m s (ph:phase) :
    s State = number ph -> Cycle.bus (number ph)=false -> number ph <> number Halt ->
    Path.moves io m Idle s 1 [] m Idle (step s).
  Proof. intros S B H. apply Path.internal;[now rewrite S|now rewrite S|reflexivity]. Qed.

  Section Port.
    Context {M:Type} (io:port M) (t:file) (h a:N) (r:phase)
      (T:ordinary t) (L:launched t h a r) (U:suitable h r=true).
    Theorem receiving m m' v q :
      bit 7 h=false -> query h a r=q ->
      read io m q=Some (m',v) -> v<Octets.radix (size q) ->
      let z:=ReadPacket.finish t v in
      Path.moves io m Idle t 13 [Read q v] m' Idle z /\
      ordinary z /\ z State=number r /\ z Data=v.
    Proof.
      intros D Q A B z. destruct (packet _ _ _ _ T L U) as [K C].
      destruct L as [_ [H [_ R]]]. rewrite <-H in D. rewrite <-Q,<-C in *.
      pose proof (ReadPacket.success io t K D _ _ _ A B) as P.
      split;[exact P|]. split;[split|split].
      - exact (remains _ _ _ _ _ _ _ _ _ P (proj1 T)).
      - exact (proj2 T).
      - exact R.
      - reflexivity.
    Qed.
    Theorem sending m m' v q :
      bit 7 h=true -> query h a r=q ->
      v=t Data mod Octets.radix (size q) -> write io m q v=Some m' ->
      let z:=WritePacket.finish t in
      Path.moves io m Idle t (5+size q) [Write q v] m' Idle z /\
      ordinary z /\ z State=number r.
    Proof.
      intros D Q A B z. destruct (packet _ _ _ _ T L U) as [K C].
      destruct L as [_ [H [_ R]]]. rewrite <-H in D. subst v. rewrite <-Q,<-C in *.
      pose proof (WritePacket.success io t K D _ _ B) as P.
      split;[exact P|]. split;[split|exact R].
      - exact (remains _ _ _ _ _ _ _ _ _ P (proj1 T)).
      - exact (proj2 T).
    Qed.
  End Port.
End Machine.
