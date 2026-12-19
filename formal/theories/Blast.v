(* SPDX-License-Identifier: Apache-2.0 *)
(* Symbolically interpret every operation used in Sable. A partial lookup
   implementation may fail when a node is missing, but failure can never
   witness agreement on a checked output. *)
From Sable Require Export Processor Combinational.
From Coq Require Import Bool Lia ZArith.
Import TypedSyntax PrimTyped Combinational Processor.

Module Blast.
  Record Algebra (T:Type) := {
    k : bool -> T;
    flip : T -> T;
    meet : T -> T -> T
  }.
  Arguments k {_} _ _.
  Arguments flip {_} _ _.
  Arguments meet {_} _ _ _.
  Record Sound {T} (a:Algebra T) (D:T -> bool -> Prop) := {
    k_ok : forall b, D (k a b) b;
    flip_ok : forall u x, D u x -> D (flip a u) (negb x);
    meet_ok : forall u x v y, D u x -> D v y -> D (meet a u v) (x && y)
  }.
  Section Rel.
    Context {T:Type} (D:T -> bool -> Prop).
    Fixpoint matches {n} (u:vect T n) (x:bits n) : Prop :=
      match n as m return vect T m -> bits m -> Prop with
      | 0 => fun _ _ => True
      | S m => fun u x => D (vect_hd u) (vect_hd x) /\
                             matches (vect_tl u) (vect_tl x)
      end u x.

    Lemma point f g (E : forall u x, D u x -> D (f u) (g x)) :
      forall n (u:vect T n) x, matches u x -> matches (vect_map f u) (vect_map g x).
    Proof.
      induction n; intros u x M; [exact I|].
      destruct M. split; [apply E|apply IHn]; assumption.
    Qed.
    Lemma pairs f g (E : forall u x v y, D u x -> D v y -> D (f u v) (g x y)) :
      forall n (u v:vect T n) x y, matches u x -> matches v y ->
      matches (vect_map2 f u v) (vect_map2 g x y).
    Proof.
      induction n; intros u v x y M N; [exact I|].
      destruct M,N. split; [apply E|apply IHn]; assumption.
    Qed.
    Lemma append n m (u:vect T n) (v:vect T m) x y :
      matches u x -> matches v y -> matches (vect_app u v) (vect_app x y).
    Proof.
      revert u x. induction n; intros u x M N; [exact N|].
      destruct M. split; [assumption|apply IHn; assumption].
    Qed.
    Lemma same_bit n u x : D u x ->
        matches (vect_const n u) (vect_const n x).
    Proof. intro H. induction n; [exact I|]. split; assumption. Qed.
    Lemma cast n m (e:n=m) (u:vect T n) x :
      matches u x -> matches (eq_rect n (vect T) u m e) (eq_rect n (vect bool) x m e).
    Proof. destruct e. auto. Qed.
    Lemma drop n m (u:vect T n) x :
      matches u x -> matches (vect_skipn m u) (vect_skipn m x).
    Proof.
      revert m u x. induction n; intros [|m] u x M; try exact I.
      - cbn [vect_skipn]. apply cast. exact M.
      - apply IHn. exact (proj2 M).
    Qed.
    Lemma take n m (u:vect T n) x :
      matches u x -> matches (vect_firstn m u) (vect_firstn m x).
    Proof.
      revert m u x. induction n; intros [|m] u x M; try exact I.
      destruct M. split; [assumption|apply IHn; assumption].
    Qed.
    Lemma slice_ok n (u:vect T n) x zero off len :
      D zero false -> matches u x ->
      matches (vect_extend_end_firstn (vect_firstn len (vect_skipn off u)) zero)
              (Bits.slice off len x).
    Proof.
      intros Z M. unfold Bits.slice, vect_extend_end_firstn, vect_extend_end.
      apply cast, cast, append; [apply take,drop|apply same_bit]; assumption.
    Qed.
    Lemma last_ok n (u:vect T n) x zero :
      D zero false -> matches u x -> D (vect_last_default zero u) (Bits.msb x).
    Proof.
      destruct n; intros H M; [exact H|]. revert u x M.
      induction n; intros u x M; [exact (proj1 M)|apply IHn; exact (proj2 M)].
    Qed.
  End Rel.

  Section BitsOps.
    Context {T:Type} (a:Algebra T).
    Definition join u v := flip a (meet a (flip a u) (flip a v)).
    Definition xor u v := meet a (join u v) (flip a (meet a u v)).
    Definition choose c u v := join (meet a c u) (meet a (flip a c) v).
    Definition negate {n} (u:vect T n) := vect_map (flip a) u.
    Fixpoint add {n} : vect T n -> vect T n -> T -> vect T n * T :=
      match n return vect T n -> vect T n -> T -> vect T n * T with
      | 0 => fun _ _ c => (vect_nil,c)
      | S n => fun u v c =>
        let p := xor (vect_hd u) (vect_hd v) in
        let g := meet a (vect_hd u) (vect_hd v) in
        let '(r,cout) := add (vect_tl u) (vect_tl v) (join g (meet a p c)) in
        (vect_cons (xor p c) r,cout)
      end.
    Definition sub {n} (u v:vect T n) := add u (negate v) (k a true).
    Fixpoint equal {n} : vect T n -> vect T n -> T :=
      match n return vect T n -> vect T n -> T with
      | 0 => fun _ _ => k a true
      | S n => fun u v => meet a (flip a (xor (vect_hd u) (vect_hd v)))
                                    (equal (vect_tl u) (vect_tl v))
      end.
    Definition lt {n} signed (u v:vect T n) :=
      let less := flip a (snd (sub u v)) in
      let sx := vect_last_default (k a false) u in
      let sy := vect_last_default (k a false) v in
      if signed : bool then choose (xor sx sy) sx less else less.
    Definition order {n} signed c (u v:vect T n) :=
      match c with
      | cLt => lt signed u v
      | cGt => lt signed v u
      | cGe => flip a (lt signed u v)
      | cLe => flip a (lt signed v u)
      end.
    Context (D:T -> bool -> Prop) (OK:Sound a D).
    Lemma join_ok u x v y : D u x -> D v y -> D (join u v) (x || y).
    Proof.
      intros X Y. replace (x || y) with (negb (negb x && negb y)) by now destruct x,y.
      unfold join. apply (flip_ok _ _ OK), (meet_ok _ _ OK); apply (flip_ok _ _ OK); assumption.
    Qed.
    Lemma xor_ok u x v y : D u x -> D v y -> D (xor u v) (xorb x y).
    Proof.
      intros X Y. replace (xorb x y) with ((x || y) && negb (x && y)) by now destruct x,y.
      unfold xor. apply (meet_ok _ _ OK); [apply join_ok|apply (flip_ok _ _ OK), (meet_ok _ _ OK)]; assumption.
    Qed.
    Lemma choose_ok w c u x v y : D w c -> D u x -> D v y ->
        D (choose w u v) (if c then x else y).
    Proof.
      intros C X Y. replace (if c then x else y) with (c && x || negb c && y) by now destruct c,x,y.
      unfold choose. apply join_ok; apply (meet_ok _ _ OK); try apply (flip_ok _ _ OK); assumption.
    Qed.
    Lemma negate_ok n (u:vect T n) x : matches D u x -> matches D (negate u) (Bits.neg x).
    Proof. apply point. exact (flip_ok _ _ OK). Qed.
    Lemma cell x y z :
      (N.b2n (xorb (xorb x y) z) + 2 * N.b2n ((x && y) || (xorb x y && z)) =
       N.b2n x + N.b2n y + N.b2n z)%N.
    Proof. now destruct x,y,z. Qed.
    Lemma add_ok n (u v:vect T n) w x y z :
      matches D u x -> matches D v y -> D w z ->
      exists r c, matches D (fst (add u v w)) r /\ D (snd (add u v w)) c /\
        (Bits.to_N r + N.b2n c * 2 ^ N.of_nat n = Bits.to_N x + Bits.to_N y + N.b2n z)%N.
    Proof.
      revert u v w x y z. induction n; intros u v w x y z X Y Z.
      - exists Bits.nil,z. split; [exact I|]. split; [assumption|now destruct z].
      - destruct X as [X U], Y as [Y V].
        pose proof (xor_ok _ _ _ _ X Y) as P.
        pose proof (join_ok _ _ _ _ (meet_ok _ _ OK _ _ _ _ X Y)
                              (meet_ok _ _ OK _ _ _ _ P Z)) as K.
        destruct (IHn _ _ _ _ _ _ U V K) as [r [c [R [C E]]]].
        exists (vect_cons (xorb (xorb (Bits.hd x) (Bits.hd y)) z) r),c.
        cbn [add] in *. destruct (add (vect_tl u) (vect_tl v) _) as [t k'] eqn:G.
        split; [split; [apply xor_ok; assumption|exact R]|].
        split; [exact C|].
        rewrite Bits.to_N_cons, (Bits.to_N_S x), (Bits.to_N_S y), Nat2N.inj_succ, N.pow_succ_r'.
        pose proof (cell (Bits.hd x) (Bits.hd y) z). unfold N.b2n in *. nia.
    Qed.
    Lemma plus_ok n (u v:vect T n) x y :
      matches D u x -> matches D v y ->
      matches D (fst (add u v (k a false))) (Bits.plus x y).
    Proof.
      intros X Y. destruct (add_ok _ _ _ _ _ _ _ X Y (k_ok _ _ OK false))
        as [r [c [R [_ E]]]].
      replace (Bits.plus x y) with r; [assumption|].
      apply Bits.to_N_inj. rewrite Bits.to_N_plus. cbn [N.b2n] in E.
      rewrite N.add_0_r in E. rewrite <- E, N.Div0.mod_add, N.mod_small;
        auto using Bits.to_N_bounded.
    Qed.
    Lemma sub_ok n (u v:vect T n) x y :
      matches D u x -> matches D v y ->
      matches D (fst (sub u v)) (Bits.minus x y) /\
      D (flip a (snd (sub u v))) (N.ltb (Bits.to_N x) (Bits.to_N y)).
    Proof.
      intros X Y. unfold sub.
      destruct (add_ok _ _ _ _ _ _ _ X (negate_ok _ _ _ Y) (k_ok _ _ OK true))
        as [r [c [R [C E]]]].
      rewrite Bits.to_N_neg in E.
      pose proof (Bits.to_N_bounded r) as B. pose proof (Bits.to_N_bounded y) as F.
      assert (K : (Bits.to_N r + N.b2n c * 2 ^ N.of_nat n =
                   2 ^ N.of_nat n + Bits.to_N x - Bits.to_N y)%N).
      { rewrite E. cbn [N.b2n]. lia. }
      split.
      - replace (Bits.minus x y) with r; [assumption|].
        apply Bits.to_N_inj. rewrite Bits.to_N_minus, <- K, N.Div0.mod_add, N.mod_small; auto.
      - replace (N.ltb (Bits.to_N x) (Bits.to_N y)) with (negb c).
        + apply (flip_ok _ _ OK). assumption.
        + symmetry. destruct c; cbn [N.b2n negb] in *; [apply N.ltb_ge|apply N.ltb_lt]; lia.
    Qed.

    Lemma equal_ok n (u v:vect T n) x y :
      matches D u x -> matches D v y -> D (equal u v) (beq_dec x y).
    Proof.
      revert u v x y. induction n; intros u v x y X Y.
      - destruct x,y. unfold beq_dec. destruct eq_dec; [apply (k_ok _ _ OK)|congruence].
      - destruct X as [X U],Y as [Y V].
        pose proof (meet_ok _ _ OK _ _ _ _
              (flip_ok _ _ OK _ _ (xor_ok _ _ _ _ X Y)) (IHn _ _ _ _ U V)) as M.
        replace (beq_dec x y) with (negb (xorb (Bits.hd x) (Bits.hd y)) &&
                                       beq_dec (Bits.tl x) (Bits.tl y)); [exact M|].
        destruct x as [[] tx], y as [[] ty]; cbn [Bits.hd Bits.tl vect_hd vect_tl].
        all: unfold beq_dec; destruct eq_dec, eq_dec; cbn in *; congruence.
    Qed.
    Lemma signed_value n (x:bits n) :
      Bits.to_2cZ x = (Z.of_N (Bits.to_N x) -
                          (if Bits.msb x then Z.of_N (2^N.of_nat n) else 0))%Z.
    Proof.
      unfold Bits.to_2cZ. destruct (Bits.msb x).
      - pose proof (Bits.to_N_bounded x). pose proof (Bits.to_N_neg n x).
        destruct (Bits.to_N (Bits.neg x)) eqn:E; lia.
      - change (Z.of_N (Bits.to_N x) = (Z.of_N (Bits.to_N x) - 0)%Z). lia.
    Qed.
    Lemma signed_test n (x y:bits n) :
      (if xorb (Bits.msb x) (Bits.msb y) then Bits.msb x
       else N.ltb (Bits.to_N x) (Bits.to_N y)) =
      Z.ltb (Bits.to_2cZ x) (Bits.to_2cZ y).
    Proof.
      rewrite !signed_value.
      pose proof (Bits.to_N_bounded x). pose proof (Bits.to_N_bounded y).
      destruct (Bits.msb x), (Bits.msb y); cbn [xorb negb]; symmetry;
        try destruct (N.ltb_spec (Bits.to_N x) (Bits.to_N y));
        (apply Z.ltb_ge || apply Z.ltb_lt); lia.
    Qed.
    Definition less {n} (s:bool) (x y:bits n) :=
      if s then Z.ltb (Bits.to_2cZ x) (Bits.to_2cZ y)
      else N.ltb (Bits.to_N x) (Bits.to_N y).
    Lemma lt_ok n (u v:vect T n) x y s :
      matches D u x -> matches D v y -> D (lt s u v) (less s x y).
    Proof.
      intros X Y. pose proof (proj2 (sub_ok _ _ _ _ _ X Y)) as L.
      destruct s; [|exact L]. unfold less. rewrite <- signed_test.
      pose proof (last_ok _ _ _ _ _ (k_ok _ _ OK false) X) as U.
      pose proof (last_ok _ _ _ _ _ (k_ok _ _ OK false) Y) as V.
      apply choose_ok; try apply xor_ok; assumption.
    Qed.
    Definition comparison {n} s c (x y:bits n) :=
      match c with
      | cLt => less s x y | cGt => less s y x
      | cGe => negb (less s x y) | cLe => negb (less s y x)
      end.
    Lemma order_ok n (u v:vect T n) x y s c :
      matches D u x -> matches D v y -> D (order s c u v) (comparison s c x y).
    Proof.
      intros X Y. destruct c; cbn [order comparison];
        try apply (flip_ok _ _ OK); apply lt_ok; assumption.
    Qed.
    Definition test_lt (c:Datatypes.comparison) := match c with Lt => true | _ => false end.
    Lemma test_gt c : Bits.is_gt c = test_lt (CompOpp c).
    Proof. now destruct c. Qed.
    Lemma test_le c : Bits.is_le c = negb (test_lt (CompOpp c)).
    Proof. now destruct c. Qed.
    Lemma test_ge c : Bits.is_ge c = negb (test_lt c).
    Proof. now destruct c. Qed.
    Lemma comparison_ok n (x y:bits n) s c :
      PrimSpecs.sigma2 (Bits2 (Compare s c n)) x y = vect_cons (comparison s c x y) vect_nil.
    Proof.
      destruct s,c; cbv beta iota zeta delta [PrimSpecs.sigma2 CircuitPrimSpecs.sigma2 BitFuns.bitfun_of_predicate
        comparison less Bits.unsigned_lt Bits.unsigned_le Bits.unsigned_ge Bits.unsigned_gt
        Bits.signed_lt Bits.signed_le Bits.signed_ge Bits.signed_gt Bits.lift_comparison];
        rewrite ?N.ltb_compare, ?Z.ltb_compare,
          ?(N.compare_antisym (Bits.to_N x) (Bits.to_N y)),
          ?(Z.compare_antisym (Bits.to_2cZ x) (Bits.to_2cZ y));
        rewrite ?test_gt, ?test_le, ?test_ge; reflexivity.
    Qed.
  End BitsOps.
End Blast.
