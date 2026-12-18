# Architecture

Sable is a non-pipelined stack machine. A rising edge advances one transfer
beat or one internal state. All logic uses the same clock. It has no RAM
macros, PLLs, clock gates or generated clocks. All flops use synchronous
reset. Operand and control stacks are indexed independently.

```text
     external store / host                     Tiny Tapeout macro
  ┌──────────────────────────┐   byte bus    ┌───────────────────────────────┐
  │ module bytes and records │◀─────────────▶│ serial transfer controller   │
  │ value and control stacks │               │   address, data, step         │
  │ memory and globals       │               ├───────────────────────────────┤
  │ host function mailbox    │               │ PC, opcode, LEB, bounds       │
  └──────────────────────────┘               │ sp, fp, cp, bp, trap state    │
                                             ├───────────────────────────────┤
                                             │      x, y → numeric issue     │
                                             │   ┌───────────┬───────────┐   │
                                             │   │ i32 / i64 │ f32 / f64 │   │
                                             │   └───────────┴───────────┘   │
                                             │       result or fault         │
                                             └───────────────────────────────┘
```

## Fault and execution boundary

Use the [WebAssembly Core 1.0 recommendation](https://www.w3.org/TR/2019/REC-wasm-core-1-20191205/).
The environment supplies the module instance, including the validated code
and resolved structure of each function. The core starts with a function
index, as in an embedding API. It reads the original instructions from their
positions in the binary. A constant-time lookup for each block, loop or if
replaces forward scans for its matching delimiter. The host does not rewrite
branches, execute numeric opcodes or compute memory addresses.

The loader uses WABT in 1.0 mode and independently checks the opcode
whitelist, single-byte block types, zero reserved bytes, custom section
names and identical branch table label types. It matches import types,
assigns canonical type IDs and checks all data and element bounds before
writing any shared object. The simulator invokes the module's start function
through the pins before making the instance available. Manually using the
loader alone leaves that step to the embedding environment.

| Opcode range, hex | Implementation |
|---|---|
| 00–05, 0b–11 | Control, branches, return, direct and indirect calls |
| 1a–1b | Drop and untyped select |
| 20–24 | Local and global transfers |
| 28–40 | Loads, stores, size and grow |
| 41–44 | Integer LEB and fixed-width float constants |
| 45–66 | Integer and float predicates |
| 67–8a | Integer operations |
| 8b–a6 | Floating-point operations |
| a7–bf | Conversions and reinterprets |

All 84 other first opcode bytes trap. The 1.0 memory, table and call
immediates do not enable additional memories, tables or reference types.

## Execution sequence

- The bus shifts addresses and data one byte at a time. A narrow read is
  right-aligned by shifting in zeros on internal cycles. No multiported RAM
  or combinational read from external storage is assumed.
- Instruction fetch takes a single byte. A separate 70-bit shift register
  collects up to ten 7-bit LEB groups. Sign or zero padding consumes the
  remaining group cycles. This handles nonminimal valid LEB encodings
  without shifting by a variable distance in one cycle.
- A binary operation pops the right operand and then the left. Both remain
  stable from issue through the numeric unit's done pulse. A successful
  result is written before fetching again. A trap prevents writeback.
- Direct calls read the function descriptor. Indirect calls first compare
  the table index unsigned against its length, reject empty entries and
  compare the requested and actual canonical signature IDs. The argument
  slots become the new parameters in place. Declared locals are zeroed.
- A function frame and each nested label occupy one control record.
  Branches can discard arbitrarily many intervening values and labels
  by restoring saved indices. A loop branch jumps to the body and retains
  its label. In 1.0 a loop label takes no branch value, even when the loop
  has a result. A branch table skips only the encoded labels preceding the
  selected target. A selector beyond the vector chooses the default.
- Loads and stores ignore alignment hints, use the actual access width
  and handle unaligned bytes. The unsigned i32 base plus u32 offset has
  a carry bit. An access is rejected if that bit is set or if the page of
  the last byte falls outside the current size. No part of a rejected store
  is issued. Growth uses 33-bit addition to detect overflow.

The [bus reference](bus.md) gives the precise record layout and reset,
host-call, result and trap protocol.

## Integer unit

i32 operations use the low word and clear the high word at writeback.
Integer arithmetic wraps modulo the selected width. Count operations,
shifts and rotates move one bit per cycle. Shift distances are masked to
five or six bits. Multiplication accumulates shifted partial products.
Restoring division consumes the dividend from the most significant end
and shifts the quotient back into the same register. Signed operations
divide magnitudes and restore signs afterward. Minimum signed integer
divided by −1 traps, while the corresponding remainder is zero.

## Floating-point unit

The two formats share a sign, signed 13-bit exponents and 64-bit unsigned
significands. Bit 62 represents one. The low bits hold guard, round and
sticky information. A one-bit right shift ORs discarded bits into bit zero.
The least significant retained bit is 39 for binary32 and 10 for binary64.
Rounding increments on more than half, or on a half with odd retained bit.
Packing handles exponent carry, gradual underflow to subnormals or signed
zero, and overflow to infinity.

| Operation | Sequence |
|---|---|
| Addition and subtraction | Order magnitudes, align the smaller operand with sticky accumulation, add or subtract, normalize and round. |
| Multiplication | Normalize both inputs, add exponents and form a serial shift-add product. Preserve the carry at each step. |
| Division | Normalize, subtract exponents and generate 63 quotient digits by trial subtraction. A nonzero remainder sets sticky. |
| Square root | Make the exponent even, consume radicand bits in pairs and try 4×root+1 at each of 61 steps. |
| ceil, floor, trunc, nearest | Shift to put the units bit at position 2. Apply the requested directed or nearest-even decision and renormalize. |
| Float to integer | Truncate toward zero and range-check the resulting magnitude, including negative fractions above −1 for unsigned destinations. |
| Integer to float, promote, demote | Feed the magnitude into the normalization and rounding path. |

Arithmetic produces a positive canonical quiet NaN where Wasm permits a NaN
result. Sign manipulation and reinterpretation preserve payload bits. Numeric
comparisons implement unordered NaN behavior and equality of the two zeros.
Min and max distinguish signed zeros. No host floating-point library,
Verilog real values or vendor floating-point IP is in the synthesis path.
