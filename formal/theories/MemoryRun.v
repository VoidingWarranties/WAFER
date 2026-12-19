(* SPDX-License-Identifier: Apache-2.0 *)
(* From Access through data transfer and stack writeback to Fetch.
   The same snapshot is used for the abstract and physical transition. *)
From Sable Require Export StackPort.
From Coq Require Import List NArith ZArith Lia Bool.
Import ListNotations Mirror PhysicalState Peripheral Machine Payload MemoryPort.
Module MemoryRun.
  Local Open Scope N_scope.
  Local Opaque Clock.next step.
  Definition tag wr n := Words.flag wr*128+(N.of_nat n-1)*16+4.
  Definition dest (wr:bool) := if wr then Fetch else Load.
  Lemma get s b addr n :
    request s pins b addr n ->
    launched (step s) (tag b n) addr (dest b).
  Proof.
    intros [H [A [T [R D]]]]. unfold launched,tag,dest. rewrite !read_step by reflexivity.
    destruct b;auto.
  Qed.
  Lemma tag_load l addr :
    suitable (tag false (bytes l)) Load = true /\
    bit 7 (tag false (bytes l)) = false /\
    query (tag false (bytes l)) addr Load = command addr (bytes l).
  Proof. cases l;repeat split;reflexivity. Qed.
  Lemma tag_store op addr :
    suitable (tag true (count op)) Fetch = true /\
    bit 7 (tag true (count op)) = true /\
    query (tag true (count op)) addr Fetch = command addr (count op).
  Proof. destruct op;repeat split;reflexivity. Qed.
  Lemma gathered snap d : Linear.image snap d ->
    forall n addr, Snapshot.gather snap addr n < Octets.radix n.
  Proof.
    intro I. induction n as [|n IH];intro addr;[now compute|].
    rewrite Octets.radix_S. cbn [Snapshot.gather].
    rewrite <-(Linear.agrees _ _ I addr).
    assert (B:Linear.peek d addr<256).
    { unfold Linear.peek. destruct (mem_lookup addr d);[apply Linear.small|lia]. }
    specialize (IH (addr+1)). lia.
  Qed.
  Lemma failed code mut snap s :
    s State=number Access -> trapped s pins ->
    Path.moves (Snapshot.closed code mut) snap Idle s 1 [] snap Idle (step s) /\
    step s State=number Halt /\ step s Status=5.
  Proof.
    intros H [S [B _]]. split;[exact (pulse _ _ _ _ H eq_refl ltac:(discriminate))|].
    now rewrite !read_step by reflexivity.
  Qed.

  Section Port.
    Context (rom mut:list N) (snap:Snapshot.store).
    Let io:=Snapshot.closed rom mut.
    Lemma loaded s l addr w m :
      ordinary s -> s State=number Access -> Linear.represents snap m ->
      request s pins false addr (bytes l) ->
      Snapshot.fetch rom snap (command addr (bytes l))=Some w ->
      let z:=StackPort.loaded s w in
      Path.moves io snap Idle s 14 [Read (command addr (bytes l)) w] snap Idle z /\
      ordinary z /\ z State=number Load /\ z Data=w /\ z SP=s SP /\ z Op=s Op.
    Proof.
      intros O S I A F z. pose proof (Machine.normal _ O ltac:(rewrite S;discriminate)) as N.
      destruct (tag_load l addr) as [U [B Q]].
      assert (R:read io snap (command addr (bytes l))=Some (snap,w)).
      { unfold io,Snapshot.closed. cbn [read]. now rewrite F. }
      assert (V:w<Octets.radix (bytes l)).
      { change ((if Snapshot.memory_ok snap addr (bytes l)
             then Some (Snapshot.gather snap addr (bytes l)) else None)=Some w) in F.
        destruct (Snapshot.memory_ok _ _ _);inversion F.
        exact (gathered _ _ (Linear.valid _ _ I) _ _). }
      destruct (receiving _ _ _ _ _ N (get _ _ _ _ A) U _ _ _ _ B Q R V)
        as [P [T [H D]]].
      split;[exact (Path.compose (pulse _ _ _ _ S eq_refl ltac:(discriminate)) P)|].
      split;[exact T|]. split;[exact H|]. split;[exact D|].
      change (step s SP=s SP /\ step s Op=s Op).
      split;apply (keep s Access);try assumption;try discriminate;reflexivity.
    Qed.
    Lemma stored s op addr snap' :
      ordinary s -> s State=number Access ->
      request s pins true addr (count op) ->
      Snapshot.change mut snap (command addr (count op))
        (Transactions.unpack (Wire.le (count op) (Clock.next s pins Data))) = Some snap' ->
      let z:=StackPort.result s in
      let v:=s Y mod Octets.radix (count op) in
      Path.moves io snap Idle s (6+count op) [Write (command addr (count op)) v] snap' Idle z /\
      ordinary z /\ z State=number Fetch /\ z SP=s SP.
    Proof.
      intros O S A C z v. pose proof (Machine.normal _ O ltac:(rewrite S;discriminate)) as N.
      destruct (tag_store op addr) as [U [B Q]].
      pose proof (get _ _ _ _ A) as G. destruct A as [_ [_ [_ [_ D]]]].
      rewrite Octets.send,(D eq_refl) in C.
      assert (E:v=step s Data mod Octets.radix (size (command addr (count op)))).
      { rewrite read_step,(D eq_refl) by reflexivity. reflexivity. }
      assert (R:write io snap (command addr (count op)) v=Some snap') by exact C.
      destruct (sending _ _ _ _ _ N G U _ _ _ _ B Q E R) as [P [T H]].
      split;[exact (Path.compose (pulse _ _ _ _ S eq_refl ltac:(discriminate)) P)|].
      split;[exact T|]. split;[exact H|]. change (step s SP=s SP).
      apply (keep s Access);try assumption;try discriminate;reflexivity.
    Qed.
  End Port.

  Definition fault io (snap:Snapshot.store) s :=
    Path.moves io snap Idle s 1 [] snap Idle (step s) /\
    step s State=number Halt /\ step s Status=5.
  Section Machine.
    Context {hf:eqtype.Equality.type} (h:host hf)
      (hs:eqtype.Equality.sort (host_state h))
      (st:store_record (eqtype.Equality.sort hf)) (f:frame) (i:nat)
      (m:memory) (snap:Snapshot.store) (rom mut:list N).
    Hypotheses (index:@smem_ind hf st (f_inst f) = Some i)
               (entry:nth_error (s_mems st) i = Some m)
               (image:Linear.represents snap m).
    Let io:=Snapshot.closed rom mut.
    Theorem reading_run s k l a off :
      backed s -> active s pins snap k off (opcode l) -> s SP < 65535 ->
      let addr:=target k+off in
      if Snapshot.memory_ok snap addr (bytes l) then
        exists v w t snap', typeof v=ty l /\
          MemoryStep.step h hs st f (MemoryStep.load_code k l a off) st [MemoryStep.const v] /\
          Path.moves io snap Idle s 28
            [Read (command addr (bytes l)) w; Write (StackPort.slot (s SP)) (Linear.raw v)]
            snap' Idle t /\
          ordinary t /\ t State=number Fetch /\ t SP=s SP+1 /\
          snap'=StackPort.added snap (s SP) (Linear.raw v) /\
          Linear.represents snap' m /\ t=StackPort.result (StackPort.loaded s w) /\
          ordinary (StackPort.loaded s w) /\ StackPort.loaded s w State=number Load
      else MemoryStep.step h hs st f (MemoryStep.load_code k l a off) st [AI_trap] /\
           fault io snap s.
    Proof.
      intros B A F addr.
      pose proof (MemoryStep.reading_step h hs st f i m snap index entry image s pins k l a off A) as Z.
      cbv zeta in Z. fold addr in Z. unfold Snapshot.memory_ok.
      pose proof (state _ _ _ _ _ _ A) as S.
      destruct (_ <=? _).
      - destruct Z as [v [w [Tv [J [D [G U]]]]]].
        destruct (loaded rom mut snap s l addr w m (conj B (normal _ _ _ _ _ _ A)) S image D (G rom))
          as [P [T [H [V [L E]]]]].
        set (z:=StackPort.loaded s w) in *.
        assert (R:z SP<65535) by now rewrite L.
        assert (O:z Op=opcode l) by (rewrite E;exact (operation _ _ _ _ _ _ A)).
        specialize (U z pins (proj2 T) eq_refl H R O V).
        destruct (StackPort.push rom mut snap z Load _ T H ltac:(discriminate) eq_refl
          ltac:(discriminate) R U) as [W [Y [X Q]]].
        rewrite L in W,Q.
        exists v,w,(StackPort.result z),(StackPort.added snap (s SP) (Linear.raw v)).
        split;[exact Tv|]. split;[exact J|]. split;[exact (Path.compose P W)|]. split;[exact Y|].
        split;[exact X|]. split;[exact Q|]. split;[reflexivity|]. split;[now apply StackPort.memory|]. split;[reflexivity|now split].
      - destruct Z as [J Q]. exact (conj J (failed rom mut snap s S Q)).
    Qed.

    Theorem writing_run s k op a off v :
      backed s -> active s pins snap k off (code op) ->
      typeof v=kind op -> s Y=Linear.raw v ->
      let addr:=target k+off in let n:=count op in
      if Snapshot.memory_ok snap addr n then
        exists m' snap' t,
          MemoryStep.step h hs st f (MemoryStep.store_code k v op a off)
            (MemoryStep.replace_mem st i m') [] /\
          Path.moves io snap Idle s (6+n)
            [Write (command addr n) (Linear.raw v mod Octets.radix n)]
            snap' Idle t /\
          ordinary t /\ t State=number Fetch /\ t SP=s SP /\ Linear.represents snap' m' /\
          snap'=Snapshot.scatter snap addr n (Linear.raw v) /\ t=StackPort.result s
      else MemoryStep.step h hs st f (MemoryStep.store_code k v op a off) st [AI_trap] /\
           fault io snap s.
    Proof.
      intros B A T V addr n.
      pose proof (MemoryStep.writing_step h hs st f i m snap index entry image
        s pins k op a off v A T V) as Z.
      cbv zeta in Z. fold addr n in Z. unfold Snapshot.memory_ok.
      pose proof (state _ _ _ _ _ _ A) as S.
      destruct (_ <=? _) eqn:M.
      - destruct Z as [m' [snap' [J [D [G U]]]]].
        destruct (stored rom mut snap s op addr snap' (conj B (normal _ _ _ _ _ _ A)) S D (G mut))
          as [P [Y [H L]]]. rewrite V in P.
        exists m',snap',(StackPort.result s). split;[exact J|].
        split;[exact P|]. split;[exact Y|]. split;[exact H|]. split;[exact L|].
        split;[exact U|]. split;[|reflexivity]. specialize (G mut).
        destruct D as [_ [_ [_ [_ Q]]]]. rewrite (Q eq_refl),V in G.
        cbn [Snapshot.change command Peripheral.region Peripheral.address Peripheral.size] in G.
        rewrite MemoryStep.scatter_low in G.
        change ((if Snapshot.memory_ok snap addr n
                 then Some (Snapshot.scatter snap addr n (Linear.raw v)) else None)=Some snap') in G.
        unfold Snapshot.memory_ok in G. rewrite M in G. now inversion G.
      - destruct Z as [J Q]. exact (conj J (failed rom mut snap s S Q)).
    Qed.
  End Machine.
End MemoryRun.
