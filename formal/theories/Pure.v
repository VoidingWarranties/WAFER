(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export Progress Constants BasicControl OpcodeTyping.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror PhysicalState Machine Retire World.
Module Pure.
  Local Open Scope N_scope.
  Module S:=StackTypes.
  Module B:=BasicControl.
  Module I:=NumericInstruction.
  Module R:=ArithmeticRow.
  Lemma operands d vs pre :
    S.types vs=pre++OpcodeTyping.args (R.unary d) (R.source d) ->
    exists args rest, vs=I.inputs args rest /\ S.types rest=pre /\ R.accepts d args=true.
  Proof.
    unfold OpcodeTyping.args. destruct (R.unary d) eqn:U;intro H.
    - destruct (S.one _ _ _ H) as [v [rest [-> [T A]]]].
      exists (I.one v),rest. split;[reflexivity|]. split;[exact T|].
      cbn [R.accepts]. now rewrite U,(S.agree _ _ A).
    - destruct (S.two _ _ _ _ H) as [x [y [rest [-> [T [A D]]]]]].
      exists (I.two x y),rest. split;[reflexivity|]. split;[exact T|].
      cbn [R.accepts]. now rewrite U,(S.agree _ _ A),(S.agree _ _ D).
  Qed.
  Lemma inputs a vs : I.inputs a vs=I.inputs a []++vs.
  Proof. destruct a;reflexivity. Qed.
  Section Host.
    Context {hf:eqtype.Equality.type} (h:host hf)
      (hs:eqtype.Equality.sort (host_state h)).
    Local Notation verifies := (Progress.verified h hs).
    Theorem arithmetic a x d b :
      Reader.byte a=Some (x,b) -> NumericCatalog.lookup x=Some d -> verifies a (R.inst d) b.
    Proof.
      intros E D p st m s f base vs es lab ret outs A P T.
      apply (proj1 (OpcodeTyping.typing _ _ D _ _ _)) in T.
      destruct T as [pre [T ->]].
      destruct (operands _ _ _ T) as [args [rest [-> [<- V]]]].
      destruct (NumericCatalog.retire x d args _ (mut p) _ _ _ _ _ _ D V P E)
        as [[v|k] [n [K [W [[L _] Q]]]]];rewrite inputs.
      - destruct Q as [t G].
        eapply (Progress.normal h hs _ _ _ _ _ _ _ _ _ _ _ _ [v] _ _ _ A);
          [exact (Flow.simple h hs _ _ _ _ W)| |exact L|exact G|].
        + cbn [app]. rewrite S.cons. now rewrite K.
        + apply scratch_write;now left.
      - eapply Progress.fault;[apply r_simple;exact W| |exact L|exact Q].
        unfold R.correct in K. lia.
    Qed.
    Theorem integer a w b z c :
      Reader.byte a=Some (Constants.int_op w,b) ->
      Reader.leb true (WasmWord.width w) b=Some (z,c) ->
      verifies a (BI_const (WasmWord.pack w z)) c.
    Proof.
      intros E L p st m s f base vs es lab ret outs A P T.
      destruct (Constants.integer _ (mut p) _ _ _ _ _ _ _ _ _ P E L) as [ev [_ Q]].
      apply BI_const_typing in T. subst outs. eapply Progress.push;[exact A|exact P| |exact Q].
      unfold Flow.code. rewrite Flow.cons,<-app_assoc. left. now repeat split.
    Qed.
    Theorem float a w b xs c :
      Reader.byte a=Some (Constants.fp_op w,b) ->
      Reader.many (Constants.size w) Reader.byte b=Some (xs,c) ->
      verifies a (BI_const (Constants.floating w (Transactions.unpack xs))) c.
    Proof.
      intros E L p st m s f base vs es lab ret outs A P T.
      pose proof (Constants.float _ (mut p) _ _ _ _ _ _ _ _ _ P E L) as Q.
      apply BI_const_typing in T. subst outs. eapply Progress.push;[exact A|exact P| |exact Q].
      unfold Flow.code. rewrite Flow.cons,<-app_assoc. left. now repeat split.
    Qed.
    Theorem unreachable a b : Reader.byte a=Some (0,b) -> verifies a BI_unreachable b.
    Proof.
      intros E p st m s f base vs es lab ret outs A P T.
      destruct (B.unreachable _ (mut p) m _ _ _ (position _ _ _ _ _ _ P) E) as [R U].
      eapply (Progress.fault _ _ _ _ _ _ _ _ [] vs);[apply r_simple;exact R| | |exact U];lia.
    Qed.
    Theorem nop a b : Reader.byte a=Some (1,b) -> verifies a BI_nop b.
    Proof.
      intros E p st m s f base vs es lab ret outs A P T.
      destruct (B.nop _ (mut p) _ _ _ _ _ _ P E) as [R [t U]].
      apply Nop_typing in T. eapply (Progress.normal _ _ _ _ _ _ _ _ [] vs _ _ _ _ []);
        [exact A|apply Flow.simple;exact R|exact T| |exact U|apply scratch_refl]. lia.
    Qed.
    Theorem drop a b : Reader.byte a=Some (26,b) -> verifies a BI_drop b.
    Proof.
      intros E p st m s f base vs es lab ret outs A P T.
      apply Drop_typing in T. destruct T as [ty T].
      destruct (S.one vs outs ty T) as [v [rest [-> [K L]]]].
      destruct (B.drop _ (mut p) _ _ _ _ _ _ _ P E) as [R [t U]].
      eapply (Progress.normal _ _ _ _ _ _ _ _ [v] rest _ _ _ _ []);
        [exact A|apply Flow.simple;exact R|exact K| |exact U|apply scratch_refl]. lia.
    Qed.
    Theorem select a b : Reader.byte a=Some (27,b) -> verifies a BI_select b.
    Proof.
      intros E p st m s f base vs es lab ret outs A P T.
      apply Select_typing in T. destruct T as [pre [ty [T ->]]].
      destruct (S.top_i32 vs pre [ty;ty] T) as [n [ws [-> G]]].
      destruct (S.two _ _ _ _ G) as [x [y [rest [-> [<- [X Y]]]]]].
      destruct (B.select _ (mut p) _ _ _ _ _ _ _ _ _ P E) as [R [t U]].
      eapply (Progress.normal _ _ _ _ _ _ _ _ [VAL_int32 n;y;x] rest _ _ _ _ [B.choose n x y]);
        [exact A|apply Flow.simple;exact R| | |exact U|apply scratch_write;now left].
      - cbn [app]. rewrite S.cons. unfold B.choose. destruct (_ =? 0);[now rewrite Y|now rewrite X].
      - lia.
    Qed.
  End Host.
End Pure.
