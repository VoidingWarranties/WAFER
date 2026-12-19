(* SPDX-License-Identifier: Apache-2.0 *)
(* Combinational words with two interpretations. The graph is built
   with AND, inversion and constants. Numeric evaluation uses exact
   widths and little-endian unsigned vectors. *)
From Sable Require Export Cut Words.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Blast Words.
Module BitNet.
  Local Open Scope N_scope.
  Definition frame:=nat->bool.
  Definition circuit n:=forall T:Type,Algebra T->(nat->T)->vect T n.
  Definition gate:=forall T:Type,Algebra T->(nat->T)->T.
  Record wire (n:nat):= W {
    build:circuit n;
    num:frame->N;
    sound:forall T a (D:T->bool->Prop) v f,
      Sound a D -> (forall i,D (v i) (f i)) ->
      exists x:bits n,matches D (build T a v) x /\ Bits.to_N x=num f
  }.
  Record bit:= B {
    expr:gate;
    val:frame->bool;
    true_bit:forall T a (D:T->bool->Prop) v f,
      Sound a D -> (forall i,D (v i) (f i)) -> D (expr T a v) (val f)
  }.
  Arguments W {_} _ _ _.
  Arguments build {_} _ _ _ _.
  Arguments num {_} _ _.
  Arguments sound {_} _ {_ _ _ _ _} _ _.
  Arguments true_bit _ {_ _ _ _ _} _ _.
  Definition pin n (i:nat):wire n.
  Proof.
    refine (W (fun T _ v=>Pins.pack n v i) (fun f=>Bits.to_N (Pins.pack n f i)) _).
    intros T a D v f A H. exists (Pins.pack n f i). split;[|reflexivity].
    revert i. induction n;intro i;[exact I|]. split;[apply H|apply IHn].
  Defined.
  Definition switch i:bit:=
    B (fun T _ v=>v i) (fun f=>f i) (fun T a D v f A H=>H i).
  Definition lit n (x:N):wire n.
  Proof.
    refine (W (fun T a v=>vect_map (k a) (Bits.of_N n x)) (fun _=>clip n x) _).
    intros T a D v f A H. exists (Bits.of_N n x).
    split;[apply Symbolic.const_ok;exact A|apply Bits.to_N_of_N_mod].
  Defined.
  Definition constant b:=B (fun T a _=>k a b) (fun _=>b)
    (fun T a D v f A _=>k_ok a D A b).
  Definition logic (x:bit):wire 1.
  Proof.
    refine (W (fun T a v=>vect_cons (expr x T a v) vect_nil) (fun f=>flag (val x f)) _).
    intros T a D v f A H. exists (vect_cons (val x f) vect_nil).
    split;[exact (conj (true_bit x A H) I)|apply Words.single].
  Defined.
  Definition test (x:wire 1):bit.
  Proof.
    refine (B (fun T a v=>vect_hd (build x T a v)) (fun f=>truth (num x f)) _).
    intros T a D v f A H. destruct (sound x A H) as [u [U <-]].
    rewrite Words.test. exact (proj1 U).
  Defined.
  Definition inv (u:bit):= B (fun T a v=>flip a (expr u T a v)) (fun f=>negb (val u f))
    (fun T a D v f A H=>flip_ok a D A _ _ (true_bit u A H)).
  Definition conjb (x y:bit):=B (fun T a v=>meet a (expr x T a v) (expr y T a v))
    (fun f=>val x f && val y f)
    (fun T a D v f A H=>meet_ok a D A _ _ _ _ (true_bit x A H) (true_bit y A H)).
  Definition disjb (x y:bit):=B (fun T a v=>join a (expr x T a v) (expr y T a v))
    (fun f=>val x f || val y f)
    (fun T a D v f A H=>join_ok a D A _ _ _ _ (true_bit x A H) (true_bit y A H)).
  Definition xorb' (x y:bit):=B (fun T a v=>xor a (expr x T a v) (expr y T a v))
    (fun f=>xorb (val x f) (val y f))
    (fun T a D v f A H=>Blast.xor_ok a D A _ _ _ _ (true_bit x A H) (true_bit y A H)).
  Definition same (x y:bit):bit.
  Proof.
    refine (B (expr (inv (xorb' x y))) (fun f=>Bool.eqb (val x f) (val y f)) _).
    intros T a D v f A H.
    replace (Bool.eqb (val x f) (val y f)) with (negb (xorb (val x f) (val y f))) by
      (destruct (val x f),(val y f);reflexivity).
    exact (true_bit (inv (xorb' x y)) A H).
  Defined.
  Definition chooseb (c x y:bit):=B
    (fun T a v=>choose a (expr c T a v) (expr x T a v) (expr y T a v))
    (fun f=>if val c f then val x f else val y f)
    (fun T a D v f A H=>choose_ok a D A _ _ _ _ _ _ (true_bit c A H) (true_bit x A H) (true_bit y A H)).
  Definition mux {n} (c:bit) (x y:wire n):wire n.
  Proof.
    refine (W (fun T a v=>vect_map2 (choose a (expr c T a v)) (build x T a v) (build y T a v))
      (fun f=>if val c f then num x f else num y f) _).
    intros T a D v f A H. destruct (sound x A H) as [u [U <-]],(sound y A H) as [w [V <-]].
    exists (if val c f then u else w).
    split;[exact (Symbolic.mux_ok _ _ A _ _ _ _ _ _ _ (true_bit c A H) U V)|now destruct (val c f)].
  Defined.
  Definition equal {n} (x y:wire n):bit.
  Proof.
    refine (B (fun T a v=>Blast.equal a (build x T a v) (build y T a v))
      (fun f=>num x f=?num y f) _).
    intros T a D v f A H. destruct (sound x A H) as [u [U <-]],(sound y A H) as [w [V <-]].
    rewrite <-Words.equal_ok. exact (Blast.equal_ok a _ A _ _ _ _ _ U V).
  Defined.
  Definition less {n} (x y:wire n):bit.
  Proof.
    refine (B (fun T a v=>order a false cLt (build x T a v) (build y T a v))
      (fun f=>num x f<?num y f) _).
    intros T a D v f A H. destruct (sound x A H) as [u [U <-]],(sound y A H) as [w [V <-]].
    pose proof (Words.less n false u w) as E. change (Blast.less false u w = (Bits.to_N u <? Bits.to_N w)) in E. rewrite <-E. exact (order_ok a _ A _ _ _ _ _ false cLt U V).
  Defined.
  Definition leq {n} (x y:wire n):bit.
  Proof.
    refine (B (expr (inv (less y x))) (fun f=>num x f<=?num y f) _).
    intros T a D v f A H. rewrite N.leb_antisym. exact (true_bit (inv (less y x)) A H).
  Defined.
  Definition part {n} (k0:nat) m (x:wire n):wire m.
  Proof.
    refine (W (fun T a v=>vect_extend_end_firstn (vect_firstn m (vect_skipn k0 (build x T a v))) (k a false))
      (fun f=>field k0 m (num x f)) _).
    intros T a D v f A H. destruct (sound x A H) as [u [U <-]]. exists (Bits.slice k0 m u).
    split;[apply slice_ok;[apply k_ok;exact A|assumption]|apply Words.slice].
  Defined.
  Definition cat {n m} (x:wire n) (y:wire m):wire (m+n).
  Proof.
    refine (W (fun T a v=>vect_app (build y T a v) (build x T a v))
      (fun f=>num x f*modulus m + num y f) _).
    intros T a D v f A H. destruct (sound x A H) as [u [U <-]],(sound y A H) as [w [V <-]].
    exists (vect_app w u). split;[now apply Blast.append|exact (Bits.to_N_app u w)].
  Defined.
  Definition plus {n} (x y:wire n):wire n.
  Proof.
    refine (W (fun T a v=>fst (add a (build x T a v) (build y T a v) (k a false)))
      (fun f=>clip n (num x f+num y f)) _).
    intros T a D v f A H. destruct (sound x A H) as [u [U <-]],(sound y A H) as [w [V <-]].
    exists (Bits.plus u w). split;[exact (plus_ok a _ A _ _ _ _ _ U V)|apply Bits.to_N_plus].
  Defined.
  Definition bor {n} (x y:wire n):wire n.
  Proof.
    refine (W (fun T a v=>vect_map2 (join a) (build x T a v) (build y T a v))
      (fun f=>N.lor (num x f) (num y f)) _).
    intros T a D v f A H. destruct (sound x A H) as [u [U <-]],(sound y A H) as [w [V <-]].
    exists (Bits.or u w). split;[exact (pairs _ _ _ (join_ok _ _ A) _ _ _ _ _ U V)|apply Words.or_ok].
  Defined.
  Definition sum {n} (x:wire n) v:=plus x (lit n v).
  Definition is {n} (x:wire n) v:=equal x (lit n v).
  Definition pick {n} i (x:wire n):=test (part i 1 x).
  Definition pad {n} m (x:wire n):=cat (lit m 0) x.
  Definition keep {n} m (x:wire n):wire m.
  Proof.
    refine (W (build (part 0 m x)) (fun f=>clip m (num x f)) _).
    intros T a D v f A H. rewrite <-(N.div_1_r (num x f)).
    exact (sound (part 0 m x) A H).
  Defined.
  Definition raise {n} m (x:wire n):wire (m+n).
  Proof.
    refine (W (build (cat x (lit m 0))) (fun f=>N.shiftl (num x f) (N.of_nat m)) _).
    intros T a D v f A H. destruct (sound (cat x (lit m 0)) A H) as [u [U E]].
    exists u. split;[exact U|]. rewrite E. change (num x f * modulus m + clip m 0=N.shiftl (num x f) (N.of_nat m)).
    unfold clip,modulus. now rewrite N.Div0.mod_0_l,N.add_0_r,N.shiftl_mul_pow2.
  Defined.
  Definition sized:= {n:nat & wire n}.
  Definition bus {n} (x:wire n):sized:=existT wire n x.
  Definition one (x:bit):=bus (logic x).
  Definition meaning f (x:sized):=(projT1 x,num (projT2 x) f).
  Definition encode (x:nat*N):=vect_to_list (Bits.of_N (fst x) (snd x)).
  Definition flatten {T} (a:Algebra T) v (x:sized):=vect_to_list (build (projT2 x) T a v).
  Theorem verified ps {T} (a:Algebra T) (D:T->bool->Prop) v f :
    Sound a D -> (forall i,D (v i) (f i)) ->
    Forall2 D (flat_map (flatten a v) ps) (flat_map encode (map (meaning f) ps)).
  Proof.
    intros A H. induction ps as [|[n x] ps IH];[constructor|].
    cbn [flat_map map]. apply Forall2_app;[|exact IH].
    destruct (sound x A H) as [u [U E]].
    unfold flatten,encode,meaning. cbn [projT1 projT2 fst snd].
    rewrite <-E,Bits.of_N_to_N. now apply Cut.list_ok.
  Qed.
End BitNet.
