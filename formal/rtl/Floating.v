(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export States.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope hw_scope.

Module FloatUnit.
  Definition comparing := le op 0x66.
  Definition to_integer := range 0xa8 0xab ||| range 0xae 0xb1.
  Definition from_integer := range 0xb2 0xb5 ||| range 0xb7 0xba.
  Definition resize := opcodes [0xb6;0xbb].
  Definition word64 := mux to_integer (ge op 0xae) (range 0xb4 0xb5 ||| ge op 0xb9).
  Definition unsigned := mux to_integer (atbit 0 op) (atbit 0 op ^^^ ge op 0xb7).
  Definition src64 :=
    mux comparing (ge op 0x61)
      (mux to_integer (opcodes [0xaa;0xab] ||| ge op 0xb0)
        (mux resize (opcode 0xb6) (ge op 0x99))).
  Definition dst64 := mux (ge op 0xb2) (ge op 0xb7) src64.
  Definition fn := bits_lo 4 (op -! mux comparing
    (mux src64 (lit 8 0x61) (lit 8 0x5b)) (mux src64 (lit 8 0x99) (lit 8 0x8b))).

  Definition sx := signbit src64 x.
  Definition sy := signbit src64 y.
  Definition mag (v : signal 64) := mux src64 (bits_lo 63 v) (pad 32 (bits_lo 31 v)).
  Definition exponent (v : signal 64) := mux src64 (cut 52 11 v) (pad 3 (cut 23 8 v)).
  Definition frac (v : signal 64) := mux src64 (bits_lo 52 v) (zeros 29 (bits_lo 23 v)).
  Definition mx := mag x. Definition my := mag y.
  Definition ex := exponent x. Definition ey := exponent y.
  Definition fx := frac x. Definition fy := frac y.
  Definition zx := is mx 0. Definition zy := is my 0.
  Definition special (e : signal 11) := eqs e (mux src64 (lit 11 2047) (lit 11 255)).
  Definition nx := special ex &&& nonzero fx.
  Definition ny := special ey &&& nonzero fy.
  Definition unordered := nx ||| ny.
  Definition equal := (zx &&& zy) ||| ((sx ==? sy) &&& (mx ==? my)).
  Definition larger_y := cmp false cLt mx my.
  Definition less := inv equal &&& mux (sx !=? sy) sx (larger_y ^^^ sx).
  Definition raw_x := choose64 src64 x.
  Definition raw_y := choose64 src64 y.
  Definition mask := mux src64 (lit 64 0x8000000000000000) (lit 64 0x80000000).
  Definition qnan := mux dst64 (lit 64 0x7ff8000000000000) (lit 64 0x7fc00000).
  Definition bias := mux src64 (lit 13 1023) (lit 13 127).
  Definition int_sign := inv unsigned &&& signbit word64 x.
  Definition y_sign := sy ^^^ is fn 8.
  Definition product_sign := sx ^^^ sy.
  Definition infinity (s : bit) :=
    mux dst64 (s +++ lit 11 2047 +++ lit 52 0) (pad 32 (s +++ lit 8 255 +++ lit 23 0)).
  Definition zero (s : bit) :=
    mux dst64 (zeros 63 s) (pad 32 (zeros 31 s)).

  (* Both precisions enter the shared arithmetic unit with bit 62 as
     the units place. The signed exponent uses 13-bit two's complement. *)
  Definition invalid := to_integer &&& special ex.
  Definition mantissa (e : signal 11) (f : signal 52) :=
    low +++ nonzero e +++ f +++ lit 10 0.
  Definition mant_x := mux from_integer (choose64 word64 x) (mantissa ex fx).
  Definition mant_y := mantissa ey fy.
  Definition unbiased (e : signal 11) := mux (is e 0) (lit 13 1) (pad 2 e) -! bias.
  Definition exp_x := mux from_integer (lit 13 62) (unbiased ex).
  Definition exp_y := unbiased ey.
  Definition negative := mux from_integer int_sign
    (mux (inv to_integer &&& inv resize &&& among fn [9;10]) product_sign sx).
  Definition sub := sx ^^^ y_sign.
  Definition predicate := mux unordered (is fn 1)
    (cases fn [(0,equal);(1,inv equal);(2,less);(3,inv less &&& inv equal);
               (4,less ||| equal)] (inv less)).

  (* A fast result bypasses iteration. Delayed results carry a defined
     default value even before the arithmetic controller overwrites it. *)
  Definition choice := (bit * signal 64)%type.
  Definition fast_value (v : signal 64) : choice := (high,v).
  Definition delayed : choice := (low,qnan).
  Definition select (p : bit) (t f : choice) : choice :=
    (mux p (fst t) (fst f), mux p (snd t) (snd f)).
  Definition first (rows : list (bit * choice)) (d : choice) :=
    List.fold_right (fun row b => select (fst row) (snd row) b) d rows.

  Definition rounded :=
    first [(nx,fast_value qnan);(special ex ||| zx,fast_value raw_x);
      (cmp true cGe (pad 2 ex -! bias) (mux src64 (lit 13 52) (lit 13 23)),fast_value raw_x)]
      delayed.
  Definition root :=
    first [(nx ||| (sx &&& inv zx),fast_value qnan);
           (special ex ||| zx,fast_value raw_x)] delayed.
  Definition addition :=
    first [(unordered ||| (special ex &&& special ey &&& (sx !=? y_sign)), fast_value qnan);
           (special ex,fast_value (infinity sx)); (special ey,fast_value (infinity y_sign));
           (zx &&& zy,fast_value (zero (sx &&& y_sign)));
           (zx,fast_value (raw_y ^^^ mux (is fn 8) mask (lit 64 0)));
           (zy,fast_value raw_x);
           ((mx ==? my) &&& (sx !=? y_sign),fast_value (lit 64 0))] delayed.
  Definition mul_div :=
    let mul := is fn 9 in
    first [(unordered ||| mux mul (special ex &&& zy ||| special ey &&& zx)
                     (zx &&& zy ||| special ex &&& special ey), fast_value qnan);
           (special ex ||| mux mul (special ey) zy, fast_value (infinity product_sign));
           (zx ||| mux mul zy (special ey),fast_value (zero product_sign))] delayed.
  Definition min_max :=
    fast_value (mux unordered qnan
      (mux (zx &&& zy) (zero (mux (is fn 11) (sx ||| sy) (sx &&& sy)))
        (mux (less ^^^ is fn 12) raw_x raw_y))).
  Definition decision :=
    first [(comparing,fast_value (pad 63 predicate));
           (to_integer,(special ex,qnan)); (from_integer,delayed);
           (resize,first [(nx,fast_value qnan);(special ex,fast_value (infinity sx))] delayed);
           (is fn 0,fast_value (raw_x &&& inv mask));
           (is fn 1,fast_value (raw_x ^^^ mask));
           (between fn 2 5,rounded); (is fn 6,root);
           (among fn [7;8],addition); (among fn [9;10],mul_div);
           (among fn [11;12],min_max)]
      (fast_value (raw_x &&& inv mask ||| raw_y &&& mask)).
  Definition fast := fst decision.
  Definition direct := snd decision.
End FloatUnit.
