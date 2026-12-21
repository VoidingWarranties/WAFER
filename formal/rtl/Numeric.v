(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export Integer Floating.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope hw_scope.

Module Numeric.
  Module I := IntUnit.
  Module F := FloatUnit.
  Definition a := rd A. Definition b := rd B. Definition c := rd C.
  Definition ea := rd EA. Definition eb := rd EB.
  Definition sign := rd Sign.
  Definition n := rd Count.
  Definition result := choose64 (floating ||| I.wide) c.
  Definition hi := signbit I.wide a.
  Definition left_dir := among I.fn [13;16].
  Definition shift_in := mux (is I.fn 14) hi (is I.fn 17 &&& atbit 0 a).
  Definition max_exp := mux F.dst64 (lit 13 1023) (lit 13 127).
  Definition min_exp := mux F.dst64 (lit 13 (8192-1022)) (lit 13 (8192-126)).
  Definition biased := ea +! max_exp.
  Definition jam (v : signal 64) := low +++ cut 2 62 v +++ nonzero (bits_lo 2 v).
  Definition shl (v : signal 64) := bits_lo 63 v +++ low.
  Definition shr (v : signal 64) := low +++ cut 1 63 v.
  Definition inc_round :=
    mux F.dst64 (atbit 9 a &&& (atbit 10 a ||| nonzero (bits_lo 9 a)))
                (atbit 38 a &&& (atbit 39 a ||| nonzero (bits_lo 38 a))).
  Definition inc_whole :=
    cases F.fn [(2,inv sign &&& nonzero (bits_lo 2 a));(3,sign &&& nonzero (bits_lo 2 a))]
               (is F.fn 5 &&& atbit 1 a &&& (atbit 2 a ||| atbit 0 a)).
  Definition increment :=
    mux (doing Integral) (pad 61 (zeros 2 inc_whole))
      (mux F.dst64 (pad 53 (zeros 10 inc_round)) (pad 24 (zeros 39 inc_round))).
  Definition negating := in_ops [IntegerMag;Limit;NegA;NegB;ApplySign].
  Definition partial :=
    mux (doing Root) (bits_lo 62 b +++ cut 62 2 a)
      (mux (doing Divide) (bits_lo 63 a +++ signbit I.wide c)
        (mux (doing Product) c (mux negating (lit 64 0) a))).
  Definition term :=
    mux (doing Root) (bits_lo 62 c +++ lit 2 1)
      (mux (doing Product) (mux (atbit 0 b) a (lit 64 0))
        (mux (negating &&& inv (doing NegB)) a
          (mux (in_ops [Integral;Round]) increment b))).
  Definition do_sub :=
    negating ||| in_ops [Root;Quotient;Divide] ||| (doing Add &&& rd Subtract).
  (* One common two's-complement adder including the carry / no-borrow bit. *)
  Definition adder (lhs rhs : signal 64) (sub : bit) : signal 65 :=
    pad 1 lhs +! pad 1 (rhs ^^^ fill 64 sub) +! pad 64 sub.
  Definition total := adder partial term do_sub.
  Definition sum := bits_lo 64 total.
  Definition carry := atbit 64 total.
  Definition remainder := mux carry sum partial.
  Definition digit := bits_lo 63 c +++ carry.
  Definition signed_overflow :=
    mux F.word64 (atbit 63 a &&& (inv sign ||| nonzero (bits_lo 63 a)))
                 (atbit 31 a &&& (inv sign ||| nonzero (bits_lo 31 a))).
  Definition int_out := mux sign sum a.

  Definition issue_float := seqp [
    put A F.mant_x; put B F.mant_y; put C F.direct;
    put EA F.exp_x; put EB F.exp_y; put Sign F.negative; put Subtract F.sub;
    either F.invalid (putn Fault 3)
      (when_ (inv F.fast)
        (either F.to_integer (ngoto ToInt)
          (either F.from_integer (ngoto IntegerMag)
            (either F.resize (ngoto Normal)
              (either (le F.fn 5) (ngoto Integral)
                (either (among F.fn [7;8]) (ngoto Order) (ngoto Unpack)))))))].

  Definition prepare_div :=
    either (nonzero I.div_fault) (put Fault I.div_fault)
      (either I.negate_x (ngoto NegA) (either I.negate_y (ngoto NegB) (ngoto PreDiv))).
  Definition issue_integer := seqp [
    put A I.lhs; put B I.rhs; put C I.direct;
    put Sign I.negate_result; put Subtract (I.comparing ||| is I.fn 4);
    put Count (mux I.wide (lit 7 64) (lit 7 32)); putn Hits 0;
    either (ge op 0xa7) (ngoto Finish)
      (either I.comparing (either (is I.fn 0) (ngoto Finish) (ngoto Add))
        (either (le I.fn 2) (ngoto CountBits)
          (either (le I.fn 4) (ngoto Add)
            (either (is I.fn 5) (both (putn C 0) (ngoto Product))
              (either (le I.fn 9) prepare_div
                (either (le I.fn 12) (ngoto Finish)
                  (both (put Count (low +++ (I.wide &&& atbit 5 y) +++ bits_lo 5 y))
                        (ngoto Shift))))))))].
  Definition issue := when_ (in_state Issue) (seqp [
    putn Fault 0; ngoto Finish; putn Sticky 0;
    either floating issue_float issue_integer]).
  Definition tick := put Count (dec n).
  Definition count_bits :=
    either (is n 0 ||| (is I.fn 0 &&& hi) ||| (is I.fn 1 &&& atbit 0 a))
      (both (put C (pad 57 (rd Hits))) (ngoto Finish))
      (seqp [tick; put A (mux (is I.fn 0) (shl a) (shr a));
             when_ (inv (is I.fn 2) ||| atbit 0 a) (put Hits (inc (rd Hits)))]).
  Definition shift :=
    either (is n 0) (both (put C a) (ngoto Finish))
      (both tick (put A (mux left_dir (bits_lo 63 a +++ (is I.fn 16 &&& hi))
        (mux I.wide (shift_in +++ cut 1 63 a) (pad 32 (shift_in +++ cut 1 31 a)))))).
  Definition divide :=
    either (is n 1)
      (both (put A (mux (ge I.fn 8) remainder digit)) (ngoto ApplySign))
      (seqp [put C digit; put A remainder; tick]).

  Definition order := both
    (when_ F.larger_y (seqp [put A b; put B a; put EA eb; put EB ea; put Sign F.y_sign]))
    (ngoto Align).
  Definition align :=
    either ((ea ==? eb) ||| le b 1) (ngoto Add)
      (both (put B (jam b)) (put EB (inc eb))).
  Definition add :=
    either floating (both (put A sum) (ngoto Normal))
      (both (put C (mux I.comparing (pad 63 (I.predicate total)) sum)) (ngoto Finish)).
  Definition unpack := both (putn C 0)
    (either (inv (atbit 62 a)) (both (put A (shl a)) (put EA (dec ea)))
      (either (is F.fn 6)
        (seqp [when_ (atbit 0 ea) (put A (shl a));
               put EA (atbit 12 ea +++ cut 1 12 ea); putn B 0; putn Count 61; ngoto Root])
        (either (inv (atbit 62 b)) (both (put B (shl b)) (put EB (dec eb)))
          (seqp [putn Count 63; put EA (mux (is F.fn 9) (ea +! eb) (ea -! eb));
                 either (is F.fn 9) (ngoto Product) (ngoto Quotient)])))).
  Definition product :=
    let lost := rd Sticky ||| atbit 0 total in
    either (inv floating)
      (seqp [put C sum; put A (shl a); put B (shr b); tick; when_ (is n 1) (ngoto Finish)])
      (either (is n 1)
        (both (put A (cut 1 63 total +++ lost)) (ngoto Normal))
        (seqp [put C (cut 1 64 total); put Sticky lost; put B (shr b); tick])).
  Definition quotient :=
    either (is n 1)
      (both (put A (cut 1 63 digit +++ (atbit 0 digit ||| nonzero remainder))) (ngoto Normal))
      (seqp [put A (shl remainder); put C digit; tick]).
  Definition root :=
    either (is n 1)
      (both (put A (bits_lo 62 digit +++ low +++ nonzero remainder)) (ngoto Round))
      (seqp [put A (zeros 2 (bits_lo 62 a)); put B remainder; put C digit; tick]).

  Definition jam_a := both (put A (jam a)) (put EA (inc ea)).
  Definition integral :=
    either (cmp true cLt ea (lit 13 60) &&& ge a 2) jam_a
      (seqp [put A (zeros 2 (cut 2 62 sum)); putn EA 60; ngoto Normal]).
  Definition to_int :=
    either (cmp true cGt ea (lit 13 63)) (both (putn Fault 3) (ngoto Finish))
      (either (atbit 12 ea) (both (putn C 0) (ngoto Finish))
        (either (cmp true cLt ea (lit 13 62)) (both (put A (shr a)) (put EA (inc ea)))
          (both (when_ (is ea 63) (put A (shl a))) (ngoto Limit)))).
  Definition limit := seqp [
    when_ ((inv F.word64 &&& nonzero (cut 32 32 a)) |||
           mux F.unsigned (sign &&& nonzero a) signed_overflow) (putn Fault 3);
    put C (choose64 F.word64 int_out); ngoto Finish].
  Definition emit_zero := both (put C (F.zero sign)) (ngoto Finish).
  Definition normalize :=
    either (is a 0) emit_zero
      (either (atbit 63 a) jam_a
        (either (inv (atbit 62 a)) (both (put A (shl a)) (put EA (dec ea))) (ngoto Denorm))).
  Definition denormalize :=
    either (cmp true cGe ea min_exp) (ngoto Round) (either (le a 1) emit_zero jam_a).
  Definition round := both
    (either (atbit 63 sum) (both (put A (shr sum)) (put EA (inc ea))) (put A sum))
    (ngoto Pack).
  Definition packed :=
    let exp w := mux (atbit 62 a) (bits_lo w biased) (lit w 0) in
    mux (cmp true cGt ea max_exp) (F.infinity sign)
      (mux F.dst64 (sign +++ exp 11%nat +++ cut 10 52 a) (pad 32 (sign +++ exp 8%nat +++ cut 39 23 a))).

  Definition cycle := both (putn Done 0)
    (dispatch (rd NState) [
      (Idle,issue); (CountBits,count_bits); (Shift,shift);
      (NegA,both (put A sum) (either I.negate_y (ngoto NegB) (ngoto PreDiv)));
      (NegB,both (put B (choose64 I.wide sum)) (ngoto PreDiv));
      (PreDiv,seqp [put C a; putn A 0; ngoto Divide]); (Divide,divide);
      (ApplySign,both (put C int_out) (ngoto Finish));
      (IntegerMag,both (when_ sign (put A (choose64 F.word64 sum))) (ngoto Normal));
      (Order,order); (Align,align); (Add,add); (Unpack,unpack);
      (Product,product); (Quotient,quotient); (Root,root);
      (Integral,integral); (ToInt,to_int); (Limit,limit); (Normal,normalize);
      (Denorm,denormalize); (Round,round);
      (Pack,both (put C packed) (ngoto Finish))]
      (both (ngoto Idle) (putn Done 1))).
End Numeric.
