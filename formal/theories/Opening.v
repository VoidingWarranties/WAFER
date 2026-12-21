(* SPDX-License-Identifier: Apache-2.0 *)
(* Entering block, loop and both outcomes of if. One common rule
   installs the typed label or reports an exhausted control stack. *)
From WAFER Require Export Within.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine Retire World.
Import Display.
Module Opening.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module H:=History.
  Module Q:=Focus.
  Module W:=Within.
  Module P:=StackPut.
  Module O:=OpenLabel.
  Definition opening k ty yes no :=
    match k with
    | B.Plain=>BI_block (O.tf ty) yes
    | B.Repeat=>BI_loop (O.tf ty) yes
    | B.Test _=>BI_if (O.tf ty) yes no
    end.
  Definition installed k ty vs c yes e last d rest :=
    Mark vs ty (if B.loop k then Some (c,yes) else None)
      (if B.taken k then e else last) d rest.
  Lemma encoding k ty vs c yes e last d rest h :
    H.entry (installed k ty vs c yes e last d rest) h=O.label k ty h c d.
  Proof. destruct k,ty;reflexivity. Qed.
  Lemma before k ty vs yes no rest :
    Flow.code (B.inputs k vs) (opening k ty yes no::rest)=
      Flow.surround vs (O.init k ty yes no) (to_e_list rest).
  Proof.
    destruct k;try reflexivity. unfold Flow.code,Flow.surround. cbn [B.inputs].
    now rewrite Flow.cons,<-app_assoc.
  Qed.
  Lemma after k ty vs c yes e no last d rest :
    wrap (installed k ty vs c yes e last d rest) (Flow.code [] (O.chosen k yes no))=
      Flow.surround vs (O.label_body k ty yes no) (to_e_list rest).
  Proof. destruct k,ty;reflexivity. Qed.
  Section Semantics.
    Context {hf:eqtype.Equality.type} (h:host hf)
      (hs:eqtype.Equality.sort (host_state h)).
    Local Notation plus := (Flow.plus h hs).
    Local Notation many := (Flow.many h hs).
    Lemma enter p st m s f r z ls vs a k ty c yes e alt no last d rest :
      let l:=installed k ty vs c yes e last d rest in
      objects p st m -> sync s m -> f_inst f=inst p -> H.stored m s f ls ->
      at_pc (rom p) m s a (H.base s f ls) (B.inputs k vs) ->
      well p f r z (l::ls) ->
      suffix p f r z (l::ls) (O.body k c alt) (O.chosen k yes no) [] ->
      Z.header p a (B.op k) ty c d alt -> Z.valid p d -> Z.valid p alt ->
      W.progress h hs p st m s
       (Q.Point f r z ls (B.inputs k vs) a (opening k ty yes no::rest)).
    Proof.
      intros l A J F H0 G K U E V Y. pose proof (Z.header_mapped _ _ _ _ _ _ _ _ (layout _ _ _ A) E) as Map.
      destruct E as [[b [L X]] _].
      pose proof (O.execute_block _ (mut p) _ _ _ _ _ _ _ _ _ _ _ G L X V Y Map) as R.
      unfold O.opened in R. destruct (N.eqb_spec (s CP) 32767) as [C|C].
      - eapply W.exhausted;[now right| |exact R]. lia.
      - destruct R as [t [D [P0 [Cp B0]]]].
        set (out:=O.save m (s CP) k ty (H.base s f ls+N.of_nat (length vs)) c d) in *.
        assert (Ht:H.base s f (l::ls)=H.base s f ls+N.of_nat (length vs)) by apply H.base_cons.
        assert (St:H.stored out t f (l::ls)).
        { destruct B0 as [Fp [Bp _]].
          assert (Q:Operands.stack m (H.base s f (l::ls)) (saved l)).
          { rewrite Ht. change (Operands.stack m (H.base s f ls+H.len vs) vs).
            destruct k;destruct G as [_ M T0];try now rewrite M in T0.
            cbn [B.inputs length] in M,T0. rewrite Nat2N.inj_succ in M.
            destruct T0 as [_ [_ T0]]. replace (s SP-1) with (H.base s f ls+H.len vs)
              in T0 by (unfold H.len;lia). exact T0. }
          pose proof (H.append _ _ _ _ _ _ H0 Fp Bp Cp Q) as Z0.
          rewrite Ht in Z0. unfold l in Z0. rewrite encoding in Z0. exact Z0. }
        eapply (W.advance h hs _ _ _ _ _ _ _ f z (l::ls) [] (O.body k c alt) (O.chosen k yes no));
          [| |exact D|exact A|exact J|exact F|exact K|exact U|exact St| |exact B0| |].
        + intro outer. unfold W.progress,Q.term. cbn [Q.fn Q.returns Q.scopes Q.stack Q.body].
          apply (Enclose.frame h hs st f _ st f (wrap l (Flow.code [] (O.chosen k yes no))) ls r outer). unfold l. rewrite before,after.
          apply Flow.extend,Enclose.open_block.
        + lia.
        + rewrite Ht. apply (Build_at_pc _ _ _ _ _ _ (position _ _ _ _ _ _ P0)).
          * rewrite (height _ _ _ _ _ _ P0). cbn. lia.
          * exact I.
        + apply scratch_write. now right.
        + pose proof (H.depth _ _ _ _ H0) as I. split;intros;apply Snapshot.distinct;lia.
    Qed.
    Lemma nest_types C loop ty body ins outs :
      be_typing C [Z.construct loop ty body] (Tf ins outs) ->
      outs=ins++sigs ty /\
      be_typing (upd_label C ((if loop then [] else sigs ty)::tc_label C)) body (Tf [] (sigs ty)).
    Proof.
      destruct loop;intro T0.
      - apply Loop_typing in T0. destruct T0 as [pre [E [U V]]].
        change (ins=pre++[]) in E. rewrite app_nil_r in E. subst. now split.
      - apply Block_typing in T0. destruct T0 as [pre [E [U V]]].
        change (ins=pre++[]) in E. rewrite app_nil_r in E. subst. now split.
    Qed.
    Theorem nest p st m s f r z ls vs a loop ty c body e d es :
      Q.running p st m s (Q.Point f r z ls vs a (Z.construct loop ty body::es)) ->
      Z.header p a (if loop then 3 else 2) ty c d e ->
      Z.sequence p c body e -> Z.marker e 11 d -> Z.sequence p d es (closing z ls) ->
      W.progress h hs p st m s (Q.Point f r z ls vs a (Z.construct loop ty body::es)).
    Proof.
      intros [A [J [[F K [_ Y] L] G]]] E C X D.
      cbn [Q.fn Q.returns Q.stop Q.scopes Q.stack Q.pc Q.body] in *.
      destruct (S.front _ _ _ _ _ Y) as [middle [I U]].
      destruct (nest_types _ _ _ _ _ _ I) as [-> V].
      assert (R:suffix p f r z ls d es (S.types vs++sigs ty)) by now split.
      destruct loop.
      - apply (enter p st m s f r z ls vs a B.Repeat ty c body e e [] e d es);
          try assumption;[| |exact (Z.start _ _ _ _ D)|exact (Z.finish _ _ _ _ C)].
        + split;[split;[exact R|split;[exact X|now split]]|exact K].
        + now split.
      - apply (enter p st m s f r z ls vs a B.Plain ty c body e e [] e d es);
          try assumption;[| |exact (Z.start _ _ _ _ D)|exact (Z.finish _ _ _ _ C)].
        + split;[split;[exact R|now left]|exact K].
        + now split.
    Qed.
    Theorem test p st m s f r z ls vs a ty c yes e alt no last d es :
      Q.running p st m s (Q.Point f r z ls vs a (BI_if (O.tf ty) yes no::es)) ->
      Z.header p a 4 ty c d alt -> Z.sequence p c yes e ->
      Z.flipped e alt no last -> Z.sequence p alt no last -> Z.marker last 11 d ->
      Z.sequence p d es (closing z ls) ->
      W.progress h hs p st m s (Q.Point f r z ls vs a (BI_if (O.tf ty) yes no::es)).
    Proof.
      intros [A [J [[F K [_ Y] L] G]]] E C X R N D.
      cbn [Q.fn Q.returns Q.stop Q.scopes Q.stack Q.pc Q.body] in *.
      destruct (S.front _ _ _ _ _ Y) as [middle [I U]].
      apply If_typing in I. destruct I as [pre [H [-> [V W0]]]].
      destruct (S.i32 vs pre H) as [n [rest [-> <-]]].
      apply (enter p st m s f r z ls rest a (B.Test n) ty c yes e alt no last d es);
        try assumption;[| |exact (Z.start _ _ _ _ D)|exact (Z.start _ _ _ _ R)].
      - split;[split;[now split|]|exact K]. unfold installed. cbn [B.loop repeat_at ending next].
        destruct (B.taken (B.Test n));[|now left].
        destruct X as [[-> [-> _]]|H0];[now left|right;now exists alt].
      - unfold O.body,B.skip_body,O.chosen,installed. destruct (B.taken (B.Test n));now split.
    Qed.
  End Semantics.
End Opening.
