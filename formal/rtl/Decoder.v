(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export Transfer Numeric.
Import ListNotations Bus.
Local Open Scope N_scope.
Local Open Scope hw_scope.

Module DecodeUnit.
  Definition local_slot := fp +! bits_lo 16 idx.
  Definition unary := opcodes [0x45;0x50] ||| range 0x67 0x69 ||| range 0x79 0x7b |||
                      range 0x8b 0x91 ||| range 0x99 0x9f ||| ge op 0xa7.
  Definition leb_start p := seqp [putn Groups 0; put LebReturn (encoded p); goto Leb].
  Definition immediates := [0x0c;0x0d;0x0e;0x10;0x11;0x20;0x21;0x22;0x23;0x24;0x41;0x42].
  Definition read_float :=
    let single := is byte 0x43 in
    both (launch low Code pc (mux single (lit 3 3) (lit 3 7)) (lit 64 0) (encoded Push))
      (put PC (pc +! mux single (lit 32 4) (lit 32 8))).
  Definition decode := both (put Op byte)
    (switch byte [
      (0,trap 1); (1,goto Fetch);
      (5,both (put CP (dec cp)) (read Control (pad 17 (dec cp)) 7 ElseLabel));
      (0x0b,either (cp ==? bp) (goto Return) (both (put CP (dec cp)) (goto Fetch)));
      (0x0f,goto Return); (0x1a,both (put SP tos) (goto Fetch));
      (0x1b,pop SelectCond)]
      (either (between byte 2 4) (read_byte BlockType)
        (either (among byte immediates ||| between byte 0x28 0x3e) (leb_start Dispatch)
          (either (among byte [0x3f;0x40]) (read_byte Reserved)
            (either (among byte [0x43;0x44]) read_float
              (either (between byte 0x45 0xbf) (pop OperandR) (trap 8))))))).
  (* Ten 7-bit groups are shifted into the existing 6 + 64 bit register.
     Extension is explicit, including padded immediates. *)
  Definition shift_group (v : signal 7) := seqp [
    put HighGroup (cut 1 6 v);
    put Y (atbit 0 v +++ rd HighGroup +++ cut 7 57 y);
    put Groups (inc (rd Groups))].
  Definition byte_in := both (shift_group (bits_lo 7 x))
    (either (inv (atbit 7 x)) (goto Extend)
      (either (rd Groups ==? mux (opcode 0x42) (lit 4 9) (lit 4 4)) (trap 8) (goto Leb))).
  Definition extend :=
    either (is (rd Groups) 10)
      (both (when_ (rd LebReturn !=? encoded CaseIndex) (put Aux (bits_lo 32 y)))
            (put State (rd LebReturn)))
      (shift_group (fill 7 (opcodes [0x41;0x42] &&& atbit 5 (rd HighGroup)))).
  Definition decoded := switch op [
    (0x0c,goto Branch); (0x0d,pop BrIf); (0x0e,pop Switch); (0x10,goto Call);
    (0x11,read_byte Reserved); (0x20,read Values (pad 16 local_slot) 7 Push);
    (0x21,pop SetSlot); (0x22,pop SetSlot); (0x24,pop SetSlot);
    (0x23,read Globals idx 7 Push); (0x41,push (pad 32 idx)); (0x42,push y)]
    (leb_start LoadAddr).
  Definition reserved :=
    either (nonzero byte) (trap 8)
      (either (opcode 0x11) (read Boot (lit 32 0) 7 TableSize)
        (either (opcode 0x3f) (push (pad 47 (rd Pages))) (pop Grow))).
  Definition execute :=
    when_ (rd Done)
      (either (nonzero (rd Fault)) (stop (inc (pad 6 (rd Fault)))) (push Numeric.result)).
  Definition set_slot := both (when_ (opcode 0x22) (put SP (inc sp)))
    (either (opcode 0x24) (write Globals idx 7 x Fetch)
      (write Values (pad 16 local_slot) 7 x Fetch)).
  Definition transitions : list (phase * patch) := [
    (Fetch,either (is cp 0) (trap 0) (read_byte Decode)); (Decode,decode);
    (Leb,read_byte ByteIn); (ByteIn,byte_in); (Extend,extend);
    (Dispatch,decoded); (Reserved,reserved);
    (OperandR,both (put Y x) (either unary (goto Issue) (pop OperandL)));
    (OperandL,goto Issue); (Issue,goto Execute); (Execute,execute);
    (Push,push x); (SetSlot,set_slot);
    (SelectCond,both (put Condition (nonzero word)) (pop SelectR));
    (SelectR,both (put Y x) (pop SelectL));
    (SelectL,push (mux (rd Condition) x y))].
End DecodeUnit.

Module MemoryUnit.
  Definition store := ge op 0x36.
  Definition last :=
    mux (opcodes [0x2c;0x2d;0x30;0x31;0x3a;0x3c]) (lit 3 0)
      (mux (opcodes [0x2e;0x2f;0x32;0x33;0x3b;0x3d]) (lit 3 1)
        (mux (opcodes [0x28;0x2a;0x34;0x35;0x36;0x38;0x3e]) (lit 3 3) (lit 3 7))).
  Definition effective := pad 1 word +! pad 1 (mux (in_state Grow) (pad 15 (rd Pages)) idx).
  Definition last_address := effective +! pad 30 last.
  Definition outside := atbit 32 effective ||| atbit 32 last_address |||
                        cmp false cGe (cut 16 17 last_address) (rd Pages).
  Definition access :=
    either outside (trap 5)
      (launch store Mem (bits_lo 32 effective) last y (mux store (encoded Fetch) (encoded Load))).
  Definition load := push (cases op [
    (0x2c,pad 32 (fill 24 (atbit 7 x) +++ byte));
    (0x2e,pad 32 (fill 16 (atbit 15 x) +++ bits_lo 16 x));
    (0x30,fill 56 (atbit 7 x) +++ byte);
    (0x32,fill 48 (atbit 15 x) +++ bits_lo 16 x);
    (0x34,fill 32 (atbit 31 x) +++ word)] x).
  Definition grow :=
    either (cmp false cGt effective (lit 33 65536) |||
            cmp false cGt effective (pad 16 (rd MaxPages)))
      (push (lit 64 0xffffffff))
      (seqp [put Y (pad 47 (rd Pages)); put Pages (bits_lo 17 effective);
             write Boot (lit 32 1) 3 (pad 31 effective) Grown]).
  Definition transitions : list (phase * patch) := [
    (LoadAddr,pop_to (mux store (encoded StoreData) (encoded Access)));
    (StoreData,both (put Y x) (pop Access)); (Access,access); (Load,load);
    (Grow,grow); (Grown,push y)].
End MemoryUnit.
