(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export Blast.
From Coq Require Import Bool.
Import TypedSyntax PrimTyped Combinational Processor Blast.

Module Symbolic.
  Definition supported1 f :=
    match f with Bits1 (Not _ | Slice _ _ _) => true | _ => false end.
  Definition supported2 f :=
    match f with
    | Bits2 (And _ | Or _ | Xor _ | Concat _ _ | Plus _ | Minus _
            | EqBits _ _ | Compare _ _ _) => true
    | _ => false
    end.
  Fixpoint supported {g t} (e:act g t) : bool :=
    match e with
    | Read _ r => negb (observation r)
    | Const _ | ExternalCall _ _ => true
    | Unop op x => supported1 op && supported x
    | Binop op x y => supported2 op && supported x && supported y
    | If c x y => supported c && supported x && supported y
    | _ => false
    end.
  Theorem coverage : forall r, supported (result r) = true.
  Proof. destruct r; vm_compute; reflexivity. Qed.

  Section Lift.
    Context {T:Type} (a:Algebra T).
    Definition word t := vect T (type_sz t).
    Definition empty t : word t := vect_const _ (k a false).
    Definition unary op :=
      word (arg1Sig (PrimSignatures.Sigma1 op)) -> word (retSig (PrimSignatures.Sigma1 op)).
    Definition binary op :=
      word (arg1Sig (PrimSignatures.Sigma2 op)) -> word (arg2Sig (PrimSignatures.Sigma2 op)) ->
      word (retSig (PrimSignatures.Sigma2 op)).
    Definition un f : unary f :=
      match f as op return unary op with
      | Bits1 q => match q as op return unary (Bits1 op) with
        | Not _ => fun u => negate a u
        | Slice _ off len => fun u =>
            vect_extend_end_firstn (vect_firstn len (vect_skipn off u)) (k a false)
        | _ => fun _ => empty _
        end
      | _ => fun _ => empty _
      end.
    Definition bin f : binary f :=
      match f as op return binary op with
      | Bits2 q => match q as op return binary (Bits2 op) with
        | And _ => vect_map2 (meet a)
        | Or _ => vect_map2 (join a)
        | Xor _ => vect_map2 (xor a)
        | Concat _ _ => fun u v => vect_app v u
        | Plus _ => fun u v => fst (add a u v (k a false))
        | Minus _ => fun u v => fst (sub a u v)
        | EqBits _ inv => fun u v => let c := equal a u v in
                            vect_cons (if inv then flip a c else c) vect_nil
        | Compare s c _ => fun u v => vect_cons (order a s c u v) vect_nil
        | _ => fun _ _ => empty _
        end
      | _ => fun _ _ => empty _
      end.
    Context (qs:forall r, word (R r)) (pins:forall i, vect T (input_width i)).
    Fixpoint symbolic {g t} (e:act g t) : word t :=
      match e in TypedSyntax.action _ _ _ _ _ _ tau return word tau with
      | Const x => vect_map (k a) (bits_of_value x)
      | Read _ r => qs r
      | ExternalCall i _ => pins i
      | Unop f x => un f (symbolic x)
      | Binop f x y => bin f (symbolic x) (symbolic y)
      | If c x y => vect_map2 (choose a (@vect_hd T 0 (symbolic c))) (symbolic x) (symbolic y)
      | _ => empty _
      end.
    Context (D:T -> bool -> Prop) (OK:Sound a D).
    Definition covers {t} (u:word t) x :=
      matches D u (bits_of_value (tau:=t) x).
    Lemma const_ok n (x:bits n) : matches D (vect_map (k a) x) x.
    Proof.
      induction n; [exact I|]. split; [apply (k_ok _ _ OK)|apply IHn].
    Qed.
    Lemma un_ok f : supported1 f = true -> forall u x,
      @covers (arg1Sig (PrimSignatures.Sigma1 f)) u x ->
      @covers (retSig (PrimSignatures.Sigma1 f)) (un f u) (PrimSpecs.sigma1 f x).
    Proof.
      destruct f; try discriminate. destruct fn; try discriminate; intros _ u x X.
      - exact (negate_ok _ _ OK _ _ _ X).
      - apply slice_ok; [apply (k_ok _ _ OK)|exact X].
    Qed.
    Lemma bin_ok f : supported2 f = true -> forall u x v y,
      @covers (arg1Sig (PrimSignatures.Sigma2 f)) u x ->
      @covers (arg2Sig (PrimSignatures.Sigma2 f)) v y ->
      @covers (retSig (PrimSignatures.Sigma2 f)) (bin f u v) (PrimSpecs.sigma2 f x y).
    Proof.
      destruct f; try discriminate. destruct fn; try discriminate; intros _ u x v y X Y.
      - exact (pairs _ _ _ (meet_ok _ _ OK) _ _ _ _ _ X Y).
      - exact (pairs _ _ _ (join_ok _ _ OK) _ _ _ _ _ X Y).
      - exact (pairs _ _ _ (xor_ok _ _ OK) _ _ _ _ _ X Y).
      - exact (append _ _ _ _ _ _ _ Y X).
      - exact (plus_ok _ _ OK _ _ _ _ _ X Y).
      - exact (proj1 (sub_ok _ _ OK _ _ _ _ _ X Y)).
      - pose proof (equal_ok _ _ OK _ _ _ _ _ X Y) as H.
        match goal with b:bool |- _ => destruct b end; split; try exact I; [exact (flip_ok _ _ OK _ _ H)|exact H].
      - rewrite comparison_ok. split; [exact (order_ok _ _ OK _ _ _ _ _ _ _ X Y)|exact I].
    Qed.
    Lemma mux_ok n c (b:bool) (u v:vect T n) x y :
      D c b -> matches D u x -> matches D v y ->
      matches D (vect_map2 (choose a c) u v) (if b then x else y).
    Proof.
      intros C. revert u v x y.
      induction n; intros u v x y X Y; [exact I|].
      destruct X as [X U],Y as [Y V].
      specialize (IHn _ _ _ _ U V).
      pose proof (choose_ok _ _ OK _ _ _ _ _ _ C X Y) as H.
      destruct b; split; assumption.
    Qed.
    Context (s:bank) (p:inputs)
      (Q:forall r, observation r = false -> matches D (qs r) (ContextEnv.(getenv) s r))
      (P:forall i, matches D (pins i) (p i)).
    Lemma symbolic_ok g t (e:act g t) :
      supported e = true -> covers (symbolic e) (eval s p e).
    Proof.
      induction e; cbn [supported]; intro H; try discriminate.
      - apply const_ok.
      - apply andb_true_iff in H as [H Y]. apply andb_true_iff in H as [C X].
        cbn [symbolic eval]. unfold covers.
        pose proof (mux_ok _ _ _ _ _ _ _ (proj1 (IHe1 C)) (IHe2 X) (IHe3 Y)) as M.
        change (bits_of_value (tau:=bits_t 1) (eval s p e1)) with (eval s p e1) in M.
        destruct (Bits.single (eval s p e1)); exact M.
      - apply Q. now apply negb_true_iff.
      - apply andb_true_iff in H as [U X]. exact (un_ok _ U _ _ (IHe X)).
      - apply andb_true_iff in H as [H Y]. apply andb_true_iff in H as [B X].
        exact (bin_ok _ B _ _ _ _ (IHe1 X) (IHe2 Y)).
      - apply P.
    Qed.
    Local Opaque gate_step result.
    Theorem circuit r :
      matches D (symbolic (result r)) (ContextEnv.(getenv) (gate_step (lower_r s) p) r).
    Proof. rewrite compiled. exact (symbolic_ok _ _ _ (coverage r)). Qed.
  End Lift.
End Symbolic.
