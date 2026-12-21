(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export States.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope hw_scope.

Module Bus.
  Definition resume := rd Resume.
  Definition pc := rd PC.
  Definition sp := rd SP.
  Definition fp := rd FP.
  Definition cp := rd CP.
  Definition bp := rd BP.
  Definition idx := rd Aux.
  Definition header := rd Header.
  Definition step := rd Step.
  Definition byte := bits_lo 8 x.
  Definition word := bits_lo 32 x.
  Definition tos := dec sp.
  Definition valid := in_phases [Head;Addr;Payload].
  Definition reading := in_state Payload &&& inv (atbit 7 header).
  Definition halted := in_state Halt.
  Definition ready := atbit 0 (pin UIO).
  Definition failed := atbit 1 (pin UIO).
  Definition fetching := in_state Head &&& (bits_lo 4 header ==? tag Code)
                       &&& (resume ==? encoded Decode).
  Definition pins := seqp [
    putn OE 0xfc;
    put IO (fetching +++ (halted &&& nonzero (rd Status)) +++ halted +++
            reading +++ in_state Head +++ valid +++ lit 2 0);
    put Out (mux halted (rd Status)
      (mux (in_state Head) header
        (mux (in_state Addr) (bits_lo 8 (rd Address))
          (mux (in_state Payload &&& atbit 7 header) byte (lit 8 0))))) ].

  Definition stop (code : signal 8) := both (put Status code) (goto Halt).
  Definition trap code := stop (lit 8 code).
  Definition launch (wr : bit) (region : space) (addr : signal 32)
                    (last : signal 3) (v : signal 64) (next : signal 7) :=
    seqp [put Header (wr +++ last +++ tag region); put Address addr;
          when_ wr (put Data v); put Resume next; goto Head].
  Definition read (region : space) addr last next :=
    launch low region addr (lit 3 last) (lit 64 0) (encoded next).
  Definition write (region : space) addr last v next :=
    launch high region addr (lit 3 last) v (encoded next).
  Definition read_byte next := both (read Code pc 0 next) (put PC (inc pc)).
  Definition push v :=
    either (full sp) (trap 9)
      (both (write Values (pad 16 sp) 7 v Fetch) (put SP (inc sp))).
  Definition pop_to (next : signal 7) :=
    either (is sp 0) (trap 9)
      (both (launch low Values (pad 16 tos) (lit 3 7) (lit 64 0) next) (put SP tos)).
  Definition pop next := pop_to (encoded next).

  (* The environment holds an incomplete write privately until the last
     payload beat. Accepted faults halt before any progression of the beat. *)
  Definition advance :=
    when_ ready (either failed (trap 10)
      (either (in_state Head) (both (goto Addr) (putn Step 0))
        (either (in_state Addr)
          (seqp [put Address (pad 8 (cut 8 24 (rd Address))); put Step (inc step);
                 when_ (is step 3) (both (goto Payload) (putn Step 0))])
          (seqp [put Data (mux reading (pin UI) (lit 8 0) +++ cut 8 56 x);
                 put Step (inc step);
                 when_ (step ==? cut 4 3 header)
                   (put State (mux (atbit 7 header ||| is step 7) resume (encoded Pad)))])))).
  Definition align := seqp [put Data (pad 8 (cut 8 56 x)); put Step (inc step);
                            when_ (is step 7) (put State resume)].
End Bus.
