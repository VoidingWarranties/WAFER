(* SPDX-License-Identifier: Apache-2.0 *)
(* Local and global operations, including tee, in a typed expression. *)
From Sable Require Export Progress.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror PhysicalState Machine Retire World.
Module Access.
  Local Open Scope N_scope.
  Module S:=StackTypes.
  Module V:=Variables.
  Module C:=VariableClock.
  Definition immediate a x j c := exists b, Reader.byte a=Some (x,b) /\
     Reader.u32 b=Some (N.of_nat j,c).
  Definition put (tee:bool) := if tee then BI_tee_local else BI_set_local.
  Lemma assign_types f p lab ret vs tee j outs :
    be_typing (environment p f lab ret) [put tee j] (Tf (S.types vs) outs) ->
    exists old v rest,nth_error (f_locs f) j=Some old /\ vs=v::rest /\
      typeof v=typeof old /\ S.types (C.kept tee v rest)=outs.
  Proof.
    destruct tee;intro T.
    - apply Tee_local_typing in T. destruct T as [pre [ty [<- [U [_ K]]]]].
      cbn [environment tc_local] in K. destruct (S.lookup _ _ _ _ K) as [old [E <-]].
      destruct (S.one vs pre (typeof old) U) as [v [rest [-> [_ X]]]].
      now exists old,v,rest.
    - apply Set_local_typing in T. destruct T as [ty [K [U _]]].
      cbn [environment tc_local] in K. destruct (S.lookup _ _ _ _ K) as [old [E <-]].
      destruct (S.one vs outs (typeof old) U) as [v [rest [-> [F X]]]].
      now exists old,v,rest.
  Qed.
  Section Host.
    Context {hf:eqtype.Equality.type} (h:host hf)
      (hs:eqtype.Equality.sort (host_state h)).
    Local Notation verifies := (Progress.verified h hs).
    Theorem local a j c : immediate a 32 j c -> verifies a (BI_get_local j) c.
    Proof.
      intros [b [E X]] p st m s f base vs es lab ret outs A P T.
      apply Get_local_typing in T. destruct T as [ty [K [-> _]]].
      cbn [environment tc_local] in K. destruct (S.lookup _ _ _ _ K) as [v [J <-]].
      destruct (locals _ _ _ _ _ _ A) as [L B].
      destruct (V.get_local h hs st f _ (mut p) _ _ _ _ _ _ _ _ _ _ P E X L B J)
        as [R [ev [_ Q]]].
      exact (Progress.get _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A P R Q).
    Qed.
    Theorem assign a j c tee :
      immediate a (C.set_op false tee) j c -> verifies a (put tee j) c.
    Proof.
      intros [b [E X]] p st m s f base vs es lab ret outs A P T.
      destruct (assign_types _ _ _ _ _ _ _ _ T) as [old [v [rest [J [-> [D F]]]]]].
      destruct (locals _ _ _ _ _ _ A) as [L B].
      destruct (V.assign_local h hs st f _ (mut p) _ _ _ _ _ _ _ _ _ _ _ P E X L B
         (V.present _ _ _ J)) as [R [ev [t [_ [H [Q [G I]]]]]]].
      eapply (Progress.update _ _ _ _ _ _ _ _ [v] rest _ _ _ _ _
        (V.changed f j v) (C.kept tee v []));[| | |exact H| |exact (Effects.local _ _ _ _ _ _ _ _ _ _ A G J D)].
      - destruct tee;cbn [V.effects] in R.
        + destruct R as [U W]. exact (Flow.join _ _ _ _ _ _ _ _ _ _ _ (Flow.single _ _ _ _ _ _ _ _ U)
            (Flow.single _ _ _ _ _ _ _ _ W)).
        + exact (Flow.single _ _ _ _ _ _ _ _ R).
      - destruct tee;exact F.
      - lia.
      - destruct tee;exact Q.
    Qed.
    Theorem global a j c : immediate a 35 j c -> verifies a (BI_get_global j) c.
    Proof.
      intros [b [E X]] p st m s f base vs es lab ret outs A P T.
      apply Get_global_typing in T. destruct T as [ty [K [-> _]]].
      cbn [environment tc_global] in K.
      destruct (nth_error _ j) as [d|] eqn:Z;[|discriminate]. injection K as <-.
      destruct (coherent _ _ _ _ _ _ A) as [O B G _].
      destruct (G _ _ Z) as [k [g [D [J [L _]]]]].
      rewrite <-(module_id _ _ _ _ _ _ A) in B,D.
      destruct (V.get_global h hs st f _ (mut p) _ _ _ _ _ _ _ _ _ P E X B D)
        as [ev [v [[g' [H ->]] [R [_ Q]]]]].
      assert (g'=g) by congruence. subst g'. rewrite <-L.
      exact (Progress.get _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A P R Q).
    Qed.
    Theorem write a j c : immediate a 36 j c -> verifies a (BI_set_global j) c.
    Proof.
      intros [b [E X]] p st m s f base vs es lab ret outs A P T.
      apply Set_global_typing in T. destruct T as [d [ty [Z [<- [M [K _]]]]]].
      destruct (S.one vs outs (tg_t d) K) as [v [rest [-> [Y U]]]].
      destruct (coherent _ _ _ _ _ _ A) as [O B G _].
      destruct (G _ _ Z) as [k [g W]]. pose proof W as [D [J [_ [_ R]]]].
      destruct (R M) as [F I]. rewrite <-(module_id _ _ _ _ _ _ A) in B,D,I.
      destruct (V.set_global h hs st f _ (mut p) _ _ _ _ _ _ _ _ _ _ P E X B D F I)
        as [ev [st' [[g' [H ->]] [Q [_ [[t [T [N C0]]] _]]]]]].
      assert (g'=g) by congruence. subst g'.
      eapply (Progress.update _ _ _ _ _ _ _ _ [v] rest _ _ _ _ _ _ []);
       [apply Flow.single;exact Q|exact Y| |exact T|exact N|exact (Effects.global _ _ _ _ _ _ _ _ _ _ _ _ A C0 W U M)].
      lia.
    Qed.
  End Host.
End Access.
