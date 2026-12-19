(* SPDX-License-Identifier: Apache-2.0 *)
(* Pin histories that stop anywhere, including inside a partial
   multi-byte transaction. Only accepted clocks count towards length. *)
From Sable Require Export Frontier.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Processor Mirror PhysicalState Peripheral.
Module Fragments.
  Local Open Scope nat_scope.
  Local Opaque tick rule_step observe respond.
  Definition last b ps := fold_left rule_step ps b.
  Lemma cat b ps qs :
    Closed.history b (ps++qs)=Closed.history b ps++Closed.history (last b ps) qs.
  Proof.
    revert b. induction ps;intro b;[reflexivity|].
    cbn [app]. rewrite !Closed.head,IHps. reflexivity.
  Qed.
  Section Prefixes.
    Context {M:Type} (io:port M).
    Inductive prefix : M -> link -> list (inputs*lanes) -> nat -> list event -> M -> link -> Prop :=
    | nil m l : prefix m l [] 0 [] m l
    | take m l w b c t u fs ps n log out r :
       respond io m l w=Some (Drive b c t u fs) ->
       prefix u t ps n log out r ->
       prefix m l ((Cycle.pads b c,w)::ps) (S n) (fs++log) out r
    | hold m l w p ps n log out r :
       enabled w=true -> sampled p RstN=1%N -> bit 0 (sampled p UIO)=false ->
       prefix m l ps n log out r -> prefix m l ((p,w)::ps) n log out r.
    Definition edge m l s b c t u fs :=
      enabled (observe s) && negb (Closed.valid s)=false /\
      respond io m l (observe s)=Some (Drive b c t u fs).
    Definition first m l s n es out r v :=
      (n=0 /\ es=[] /\ m=out /\ l=r /\ s=v) \/
      exists b c t u fs j log,edge m l s b c t u fs /\ n=S j /\ es=fs++log /\
        Path.moves io u t (tick s (Cycle.pads b c)) j log out r v.
    Lemma uncons m l s n es out r v :
      Path.moves io m l s n es out r v -> first m l s n es out r v.
    Proof.
      intro P. induction P.
      - left. now repeat split.
      - subst s'. right. exists b,c,l',m',es,0,[].
        split;[now split|]. split;[reflexivity|rewrite app_nil_r;split;[reflexivity|exact Path.empty]].
      - destruct IHP1 as [[-> [-> [-> [-> ->]]]]|[b [c [t [u [fs [j [log [E [-> [-> T]]]]]]]]]]].
        + exact IHP2.
        + right. exists b,c,t,u,fs,(j+n'),(log++es'). split;[exact E|].
          split;[reflexivity|rewrite app_assoc;split;[reflexivity|exact (Path.compose T P2)]].
    Qed.

    Theorem split ps b m l n log tmp t :
      prefix m l (Closed.history b ps) n log tmp t ->
      forall j es out r v,n<j -> Path.moves io m l (project b) j es out r v ->
      Path.moves io m l (project b) n log tmp t (project (last b ps)) /\
      exists k fs,0<k /\ j=n+k /\ es=log++fs /\
        Path.moves io tmp t (project (last b ps)) k fs out r v.
    Proof.
      revert b m l n log tmp t. induction ps as [|p ps IH];intros b m l n log tmp t C j es out r v L T0.
      { change (prefix m l [] n log tmp t) in C. inversion C;subst.
        split;[exact Path.empty|exists j,es;auto]. }
      rewrite Closed.head in C.
      destruct (uncons _ _ _ _ _ _ _ _ T0)
        as [[Y _]|[a [c [d [u [gs [i [qs [[A D] [-> [-> T]]]]]]]]]]];[lia|].
      inversion C as [|m0 l0 w b0 c0 e y zs hs h ev o r0 V P|m0 l0 w p0 hs h ev o r0 V K G P];subst.
      - rewrite D in V. injection V as <- <- <- <- <-.
        rewrite next in T. destruct (IH _ _ _ _ _ _ _ P i _ _ _ _ ltac:(lia) T)
          as [B [k [fs [U [-> [-> Y]]]]]].
        split.
        + exact (Path.compose (Path.edge _ _ _ _ _ _ _ _ _ _ A D (next _ _)) B).
        + exists k,fs. split;[exact U|]. split;[reflexivity|]. split;[apply app_assoc|exact Y].
      - rewrite V in A. apply negb_false_iff,Closed.active_ok in A.
        pose proof (proj1 (wait_hardware _ _ A K G)) as W0.
        rewrite <-W0 in T0. pose proof (IH _ _ _ _ _ _ _ P _ _ _ _ _ L T0) as [X Y].
        rewrite W0 in X. exact (conj X Y).
    Qed.

    Theorem remaining ps b m l n log tmp t :
      prefix m l (Closed.history b ps) n log tmp t ->
      forall j z,Closed.run io j m l (project b)=Some z ->
        Path.moves io m l (project b) n log tmp t (project (last b ps)) /\
        exists k w,j=n+k /\ z=Path.add n log w /\
          Closed.run io k tmp t (project (last b ps))=Some w.
    Proof.
      revert b m l n log tmp t. induction ps as [|p ps IH];intros b m l n log tmp t C j z T0.
      { change (prefix m l [] n log tmp t) in C. inversion C;subst.
        split;[exact Path.empty|]. exists j,z. split;[reflexivity|].
        split;[destruct z;reflexivity|exact T0]. }
      rewrite Closed.head in C. pose proof T0 as T1. destruct j as [|j];[discriminate|].
      cbn [Closed.run] in T1. destruct (_ && _) eqn:A;[discriminate|].
      inversion C as [|m0 l0 w b0 c0 e y zs hs h ev o r0 V P|m0 l0 w p0 hs h ev o r0 V K G P];subst.
      - rewrite V,next in T1.
        destruct (Closed.run io j _ _ _) as [u|] eqn:D;[|discriminate].
        injection T1 as <-. destruct (IH _ _ _ _ _ _ _ P _ _ D) as [B [k [v [-> [-> Z0]]]]].
        split.
        + exact (Path.compose (Path.edge _ _ _ _ _ _ _ _ _ _ A V (next _ _)) B).
        + exists k,v. split;[reflexivity|]. split;[|exact Z0].
          unfold Path.add,Closed.prefix. cbn [Closed.log Closed.clocks Closed.status Closed.state].
          now rewrite app_assoc.
      - rewrite V in A. apply negb_false_iff,Closed.active_ok in A.
        pose proof (proj1 (wait_hardware _ _ A K G)) as W0.
        rewrite <-W0 in T0. pose proof (IH _ _ _ _ _ _ _ P _ _ T0) as [X Y].
        rewrite W0 in X. exact (conj X Y).
    Qed.

    Lemma pause m l s ps n log tmp t delays k :
      enabled (observe s) && negb (Closed.valid s)=false ->
      (forall b,project b=s -> prefix m l (Closed.history b ps) n log tmp t) ->
      forall b,project b=s ->
      prefix m l (Closed.history b (Closed.wait delays k (observe s)++ps)) n log tmp t.
    Proof.
      unfold Closed.wait. destruct (enabled (observe s)) eqn:V;[|now cbn;auto].
      cbn [andb]. rewrite negb_false_iff. intro A. apply Closed.active_ok in A.
      intro H. induction (delays k) as [|j IH];intros b B;[exact (H b B)|].
      cbn [repeat app]. rewrite Closed.head.
      apply hold;[now rewrite B|reflexivity|reflexivity|]. apply IH.
      rewrite <-B in A. now rewrite (proj1 (wait_hardware _ Closed.idle A eq_refl eq_refl)).
    Qed.
    Theorem realize n m l s es out r v :
      Path.moves io m l s n es out r v ->
      forall delays b,project b=s ->
      prefix m l (Closed.history b (Closed.drive io n delays m l s)) n es out r.
    Proof.
      revert m l s es out r v. induction n as [|n IH];intros m l s es out r v T0 ds.
      - destruct (uncons _ _ _ _ _ _ _ _ T0) as [[_ [-> [-> [-> ->]]]]|[a [c [d [u [gs [i [qs [_ [K _]]]]]]]]]].
        + intros. apply nil.
        + discriminate.
      - destruct (uncons _ _ _ _ _ _ _ _ T0)
          as [[Y _]|[a [c [d [u [gs [i [qs [[A D] [K [-> T]]]]]]]]]]];[lia|].
        injection K as <-. cbn [Closed.drive]. rewrite D. apply pause;[exact A|].
        intros b B. rewrite Closed.head,B. eapply take;[exact D|].
        apply (IH _ _ _ _ _ _ _ T ds). now rewrite <-next,B.
    Qed.
    Lemma append m l hs n log tmp t :
      prefix m l hs n log tmp t ->
      forall ys k fs out r,prefix tmp t ys k fs out r ->
        prefix m l (hs++ys) (n+k) (log++fs) out r.
    Proof.
      intro T0. induction T0;intros ys k gs dst q B;[exact B| |].
      - rewrite <-app_assoc. cbn [app Nat.add]. eapply take;[exact H|now apply IHT0].
      - cbn [app]. apply hold;auto.
    Qed.
    Lemma close m l hs n log tmp t :
      prefix m l hs n log tmp t ->
      forall ys z,Closed.conversation io tmp t ys z ->
        Closed.conversation io m l (hs++ys) (Path.add n log z).
    Proof.
      intro T0. induction T0;intros ys z B;[destruct z;exact B| |].
      - cbn [app]. specialize (IHT0 _ _ B).
        pose proof (Closed.Accepted _ _ _ _ _ _ _ _ _ _ _ H IHT0) as K.
        unfold Closed.prefix,Path.add in *. cbn [Closed.state Closed.log Closed.clocks Closed.status] in K.
        now rewrite app_assoc in K.
      - cbn [app]. apply Closed.Held;auto.
    Qed.
  End Prefixes.
End Fragments.
