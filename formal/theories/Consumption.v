(* SPDX-License-Identifier: Apache-2.0 *)
(* A cursor always designates a suffix of the original, immutable
   source. Absolute byte positions survive nested sized productions. *)
From WAFER Require Export Prefix.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Reader.
Module Consumption.
  Local Open Scope N_scope.
  Definition spans a b:=exists xs,rest a=xs++rest b /\ pc b=pc a+N.of_nat (length xs).
  Definition moves {A} (p:read A) a x b := p a=Some (x,b).
  Lemma same a : spans a a.
  Proof. exists []. split;[reflexivity|now rewrite N.add_0_r]. Qed.
  Lemma compose a b c : spans a b -> spans b c -> spans a c.
  Proof.
    intros [l [E L]] [r [F K]]. exists (l++r).
    rewrite app_length,Nat2N.inj_add,<-app_assoc,E,F. split;[reflexivity|lia].
  Qed.
  Lemma sizes a b : spans a b -> pc a<=pc b /\
    pc a+N.of_nat (length (rest a))=pc b+N.of_nat (length (rest b)).
  Proof. intros [l [E L]]. rewrite E,app_length,Nat2N.inj_add. lia. Qed.
  Lemma smaller a b : spans a b -> pc a<pc b -> (length (rest b)<length (rest a))%nat.
  Proof. intro E. pose proof (sizes _ _ E). lia. Qed.
  Lemma after rom a b : CodePort.valid rom a -> spans a b -> CodePort.valid rom b.
  Proof.
    intros [L U V] [xs [E K]]. constructor;[exact L| |].
    - apply (f_equal (@length N)) in V. rewrite skipn_length,E,app_length in V. lia.
    - rewrite K,N2Nat.inj_add,Nat2N.id,Nat.add_comm,<-skipn_skipn,V,E.
      rewrite skipn_app,skipn_all,Nat.sub_diag. reflexivity.
  Qed.
  Lemma source rom : N.of_nat (length rom)<2^32 -> CodePort.valid rom (at_byte 0 rom).
  Proof. intro L. constructor;[exact L|apply N.le_0_l|reflexivity]. Qed.
  Lemma unique rom a b :
    CodePort.valid rom a -> CodePort.valid rom b -> pc a=pc b -> a=b.
  Proof.
    intros [_ _ E] [_ _ K] U. destruct a,b. cbn [pc rest] in *. congruence.
  Qed.
  Lemma then_read {A B} (p:read A) (f:A->read B) a x z :
    bind p f a=Some (x,z) <-> exists y b,p a=Some (y,b) /\ f y b=Some (x,z).
  Proof.
    unfold bind. destruct (p a) as [[y b]|];split.
    - intro E. now exists y,b.
    - intros [u [c [E F]]]. now inversion E;subst.
    - discriminate.
    - intros [u [c [E _]]]. discriminate.
  Qed.
  Lemma exact_byte a x b : expect x a=Some (tt,b) <-> byte a=Some (x,b).
  Proof.
    unfold expect,bind,check,ret,Reader.fail. destruct (byte a) as [[y c]|];[|easy].
    destruct (N.eqb_spec y x);[subst;split;congruence|split;congruence].
  Qed.
  Lemma octet a x b : byte a=Some (x,b) -> spans a b /\ pc b=pc a+1 /\ x<256.
  Proof.
    intro E. split;[exact (byte_ok _ _ _ E)|].
    destruct a as [i [|y ys]];cbn [byte rest] in E;[discriminate|].
    destruct (y <? 256) eqn:L;[|discriminate]. inversion E;subst.
    cbn [pc]. apply N.ltb_lt in L. lia.
  Qed.
  Lemma here_ok : advances here.
  Proof. intros a x t E. inversion E;subst. apply same. Qed.
  Lemma expect_ok x : advances (expect x).
  Proof. apply bind_ok;[apply byte_ok|intros;apply check_ok]. Qed.
  Lemma unsigned : advances u32.
  Proof. apply bind_ok;[apply leb_ok|intros;apply ret_ok]. Qed.
  Lemma index_ok : advances index.
  Proof.
    apply bind_ok;[apply unsigned|]. intro x. apply bind_ok;[apply check_ok|intros;apply ret_ok].
  Qed.
  Lemma many_ok {A} n (p:read A) : advances p -> advances (many n p).
  Proof.
    intro E. induction n as [|n IH];[apply ret_ok|].
    apply bind_ok;[exact E|]. intro x. apply bind_ok;[exact IH|intros;apply ret_ok].
  Qed.
  Lemma many_length {A} (p:read A) n a xs z :
    many n p a=Some (xs,z) -> length xs=n.
  Proof.
    revert a xs z. induction n;intros a xs z E;[inversion E;reflexivity|].
    apply then_read in E as [y [b [_ Q]]]. apply then_read in Q as [ys [c [V E]]].
    inversion E;subst. cbn [length]. f_equal. eapply IHn;eassumption.
  Qed.
  Lemma sized_ok {A} (p:read A) : advances p -> advances (sized p).
  Proof.
    intro E. apply bind_ok;[apply unsigned|]. intro n. apply bind_ok;[apply here_ok|].
    intro a. apply bind_ok;[exact E|]. intro x. apply bind_ok;[apply here_ok|].
    intro b. apply bind_ok;[apply check_ok|intros;apply ret_ok].
  Qed.
  Lemma measured {A} (p:read A) a x z :
    sized p a=Some (x,z) <-> exists n b,u32 a=Some (n,b) /\ p b=Some (x,z) /\ pc z=pc b+n.
  Proof.
    unfold sized,bind,here,check,ret. destruct (u32 a) as [[n b]|] eqn:U.
    - split.
      + destruct (p b) as [[v c]|] eqn:V;[|discriminate].
        destruct (N.eqb_spec (pc c) (pc b+n));[|discriminate]. intro E. inversion E;subst.
        now exists n,b.
      + intros [j [c [E [V L]]]]. inversion E;subst. now rewrite V,L,N.eqb_refl.
    - split;[discriminate|intros [n [b [E _]]];discriminate].
  Qed.

  Lemma many_app {A} (p:read A) n a xs b k ys c :
    many n p a=Some (xs,b) -> many k p b=Some (ys,c) ->
    many (n+k) p a=Some (xs++ys,c).
  Proof.
    revert a xs. induction n as [|n IH];intros a xs E F.
    - inversion E;subst. exact F.
    - apply then_read in E as [x [u [P0 Q]]].
      apply then_read in Q as [ts [v [R T0]]]. inversion T0;subst.
      cbn [Nat.add]. apply then_read. exists x,u. split;[exact P0|].
      apply then_read. exists (ts++ys),c. split;[exact (IH _ _ R F)|reflexivity].
  Qed.
  Definition vector32 {A} (p:read A) :=
    let! n:=u32 in many (N.to_nat n) p.
  Definition idx := let! n:=u32 in ret (N.to_nat n).
  Lemma idx_ok : advances idx.
  Proof. apply bind_ok;[apply unsigned|intros;apply ret_ok]. Qed.
  Lemma vector_ok {A} (p:read A) : advances p -> advances (vector32 p).
  Proof. intro P. apply bind_ok;[apply unsigned|intro;now apply many_ok]. Qed.
  Lemma idx_spec a j b :
    idx a=Some (j,b) <-> u32 a=Some (N.of_nat j,b).
  Proof.
    unfold idx,bind,ret. destruct (u32 a) as [[n c]|];[|easy].
    split;intro E;inversion E;subst;[now rewrite N2Nat.id|now rewrite Nat2N.id].
  Qed.
  Lemma vector_spec {A} (p:read A) a xs z :
    vector32 p a=Some (xs,z) <->
      exists b,u32 a=Some (N.of_nat (length xs),b) /\ many (length xs) p b=Some (xs,z).
  Proof.
    unfold vector32. rewrite then_read. split.
    - intros [n [b [E F]]]. exists b. now rewrite (many_length _ _ _ _ _ F),N2Nat.id.
    - intros [b [E F]]. exists (N.of_nat (length xs)),b. now rewrite Nat2N.id.
  Qed.
  Lemma unsigned_step a n b :
    u32 a=Some (n,b) -> pc a<pc b /\ pc b<=pc a+5 /\ n<2^32.
  Proof.
    intro H. destruct (Prefix.u32 _ _ _ H) as [K [L U]].
    destruct (leb_width _ _ _ _ _ K) as [A [B _]]. now split;[|split].
  Qed.
  Lemma consumed {A} (p:read A) bs x :
    advances p -> run p bs=Some x ->
    p (at_byte 0 bs)=Some (x,at_byte (N.of_nat (length bs)) []).
  Proof.
    intros E. unfold run. destruct (p _) as [[v [i [|y ys]]]|] eqn:P0;try discriminate.
    intro Q. injection Q as <-. destruct (E _ _ _ P0) as [l [L K]].
    cbn [rest pc] in *. rewrite app_nil_r in L. rewrite N.add_0_l in K. now rewrite L,K in *.
  Qed.
End Consumption.
