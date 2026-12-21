(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export Hardware.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope hw_scope.

(* The list order fixes the legacy binary encoding. It is not a priority
   encoding. A jump takes an element of the appropriate state type. *)
Inductive phase :=
  | Init | Entry | Limits | Fetch | Decode | Dispatch
  | Head | Addr | Payload | Pad | Halt
  | Leb | ByteIn | Extend | Reserved
  | OperandR | OperandL | Issue | Execute | Push
  | SelectCond | SelectR | SelectL | SetSlot
  | LoadAddr | StoreData | Access | Load | Grow
  | Grown | BlockType | IfCond | Targets | BrIf
  | Branch | Label | ElseLabel | Switch | Pick
  | CaseIndex | Indirect | Lookup | CheckType
  | Call | Descriptor | Enter | Clear | ImportCall
  | ImportValue | Return | Restore | Refresh | TableSize.
Scheme Equality for phase.
Inductive arithmetic :=
  | Idle | Unpack | Order | Align | Add | Product
  | Quotient | Root | Normal | Denorm | Round | Pack
  | Integral | ToInt | Limit | Finish | IntegerMag
  | CountBits | Shift | NegA | NegB | PreDiv | Divide | ApplySign.
Inductive space :=
  | Boot | Code | Values | Control | Mem | Globals
  | Funcs | Types | Table | Blocks | Host.
#[global] Instance phases : FiniteType phase.
Proof. FiniteType_t. Defined.
#[global] Instance operations : FiniteType arithmetic.
Proof. FiniteType_t. Defined.
#[global] Instance spaces : FiniteType space.
Proof. FiniteType_t. Defined.
Definition number {T} `{FiniteType T} (p : T) := N.of_nat (finite_index p).
Definition encoded (p : phase) := lit 7 (number p).
Definition tag (t : space) := lit 4 (number t).
Definition goto (p : phase) := put State (encoded p).
Definition ngoto (p : arithmetic) := putn NState (number p).
Definition in_state (p : phase) := is (rd State) (number p).
Definition doing (p : arithmetic) := is (rd NState) (number p).
Definition in_phases (ps : list phase) := among (rd State) (List.map number ps).
Definition in_ops (ps : list arithmetic) := among (rd NState) (List.map number ps).
Definition dispatch {T} `{FiniteType T} {n} (sel : signal n)
                    (rows : list (T * patch)) (d : patch) :=
  switch sel (List.map (fun row => (number (fst row),snd row)) rows) d.
Definition op := rd Op.
Definition x := rd Data.
Definition y := rd Y.
Definition opcode := is op.
Definition opcodes := among op.
Definition range := between op.
Definition ge {n} (v : signal n) z := cmp false cGe v (lit n z).
Definition le {n} (v : signal n) z := cmp false cLe v (lit n z).
Definition choose64 (wide : bit) (v : signal 64) := mux wide v (pad 32 (bits_lo 32 v)).
Definition signbit (wide : bit) (v : signal 64) := mux wide (atbit 63 v) (atbit 31 v).
Definition floating := range 0x5b 0x66 ||| range 0x8b 0xa6 |||
                       range 0xa8 0xab ||| range 0xae 0xbb.
Example encodings :
  number Init = 0 /\ number Issue = 17 /\ number TableSize = 52 /\
  number Idle = 0 /\ number ApplySign = 23 /\ number Host = 10.
Proof. repeat split; reflexivity. Qed.
