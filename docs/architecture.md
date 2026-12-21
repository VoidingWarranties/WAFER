# Architecture

Sable is a non-pipelined stack machine. A rising edge advances one transfer
beat or one internal state. All logic uses the same clock. It has no RAM
macros, PLLs, clock gates or generated clocks. All flops use synchronous
reset. Operand and control stacks are indexed independently.

The processor is written in [Kôika](../formal/rtl/), embedded in Rocq.
The [schedule](../formal/rtl/Processor.v) samples the pins before a
simultaneous update of the bus, instruction and arithmetic state. The
53 instruction phases and 24 arithmetic states share one clock. The
Tiny Tapeout flow reads [the generated Verilog](../src/sable.v).
The arithmetic tests use [a standalone numeric module](../formal/rtl/numeric_test.v)
generated from the same Kôika rules. Only the full processor enters synthesis.

```text
     external store / host                     Tiny Tapeout macro
  ┌──────────────────────────┐   byte bus    ┌───────────────────────────────┐
  │ module bytes and records │◀─────────────▶│ serial transfer controller   │
  │ value and control stacks │               │   address, data, step         │
  │ memory and globals       │               ├───────────────────────────────┤
  │ host function mailbox    │               │ PC, opcode, LEB, bounds       │
  └──────────────────────────┘               │ sp, fp, cp, bp, trap state    │
                                             ├───────────────────────────────┤
                                             │   integer and float decode    │
                                             │   ┌───────────────────────┐   │
                                             │   │ 3 × 64-bit registers  │   │
                                             │   │ shared 65-bit adder   │   │
                                             │   └───────────────────────┘   │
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

### Preparing an instance

The [verified boot path](../formal/compiler/README.md) starts with a
fixed 308-byte Wasm evaluator. Its immutable program decides syntax,
typing, links, segment bounds and initialization records. The evaluator's
single private import operates on pairs of references in external
storage. The firewall revokes access to this service before guest
execution. The controller checks the journal against the locked inputs,
prepares the indexed image and resets the processor between entries.
A start function runs once, before any exports become available.
If start traps, the controller keeps the exports private. Effects it
already committed to imported objects can remain visible.

The [C boot path](../boot/README.md) compiles a second validator to
Wasm and uses a checked receipt. Its time and storage limits differ.
The universal loader theorem applies to the evaluator path. Both
profiles limit the candidate and catalog to 1 MiB each.

The [reference loader](../tools/sable.py) uses WABT in 1.0 mode and
independently checks the opcode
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
- Instruction fetch takes a single byte. The right operand register and
  six more bits collect up to ten 7-bit LEB groups. Sign or zero padding consumes the
  remaining group cycles. This handles nonminimal valid LEB encodings
  without shifting by a variable distance in one cycle.
- A binary operation pops the right operand and then the left. The bus
  data register holds the left operand. Both operands remain stable from
  issue through the numeric unit's done pulse. A successful
  result is written before fetching again. A trap prevents writeback.
- Direct calls read the function descriptor. Indirect calls read the current
  table length, compare the index unsigned against it, reject empty entries and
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

## Shared arithmetic

Integer and floating-point instructions use the same three 64-bit
working registers and the same [65-bit adder](../formal/rtl/Numeric.v).
Its top bit is carry on addition and no-borrow on subtraction. Retaining
it makes the quotient digit, square-root trial and high product bit
available on the same edge. Separate
combinational decoders classify inputs, recognize faults and supply
simple results. The execution controller holds the operands and opcode
until the arithmetic controller finishes. No other instruction issues
in that interval. A single 32-bit temporary in the main controller holds
an index, a branch-table selector, a function ID or a local count as needed.

### Integer operations

i32 operations use the low word and clear the high word at writeback.
Integer arithmetic wraps modulo the selected width. Count operations,
shifts and rotates move one bit per cycle. Shift distances are masked to
five or six bits. Multiplication accumulates shifted partial products.
Restoring division consumes the dividend from the most significant end
and shifts the quotient back into the same register. Signed operations
divide magnitudes and restore signs afterward. Minimum signed integer
divided by −1 traps, while the corresponding remainder is zero.

### Floating-point operations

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

For every numeric opcode the unit completes within 299 more rising
edges after accepting start, provided reset stays inactive and the
opcode is held. See the [proof](verification.md#numeric-completion-bound).
This bound concerns only internal arithmetic.

## Measured execution costs

These counts come from pin-level simulation. The ready-high host accepts
every beat, including the first read byte. The [FPGA store](../fpga/README.md)
uses synchronous memory and reloads a fresh image from ROM on reset. Its
column includes that initialization and one wait cycle per read byte.
Both columns include reset and any start function.

| Workload | Opcodes fetched | Ready-high clocks | FPGA clocks |
|---|---:|---:|---:|
| 10! in i64 | 129 | 8,628 | 12,426 |
| Vector length in f64 | 24 | 1,990 | 135,415 |
| CRC-32 of nine bytes, compiled from C | 1,652 | 105,647 | 258,102 |

At 10 MHz, 8,628 clocks take 0.8628 ms. The vector and CRC examples
declare a full 64 KiB page. Initializing that page on the FPGA alone
takes 131,072 clocks. These times exclude loading the FPGA configuration,
host-side validation and the speed limit of a clock-stepping host.

After `make demo` and `make demo-c CLANG=clang-19`, reproduce the first
column of cycle counts without injected stalls. Add `--trace` to print
one line per fetched opcode.

```sh
python3 tools/run.py build/factorial.wasm fac 10
python3 tools/run.py build/length.wasm length
python3 tools/run.py build/checksum.wasm checksum
```

For the FPGA column use `make companion` and `make demo-c CLANG=clang-19`.
