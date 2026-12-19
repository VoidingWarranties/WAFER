# Sable external store protocol

Sable is a single-clock execution core. Use the [verified loader](../formal/compiler/README.md)
to prepare a guest from untrusted bytes, or enter a guest directly with a
trusted, validated image. Both modes use the same byte transactions. An
FPGA, microcontroller or simulator can provide the backing store. Addresses
and data use little-endian byte order.

## Wires and clock

| Pin | Direction at core | Meaning |
|---|---|---|
| clk | input | Everything is sampled on the rising edge. |
| rst_n | input | Synchronous active-low reset. Hold for at least two rising edges. |
| ena | input | Tiny Tapeout project select. Select the project before reset and keep it selected. |
| ui_in[7:0] | input | Read byte, sampled only on accepted read payload beats. |
| uo_out[7:0] | output | Header, address or write byte. Status code during halt. |
| uio[0] | input | READY. A beat transfers when VALID and READY are both high. |
| uio[1] | input | FAULT. An accepted beat with FAULT high aborts the transaction and traps. |
| uio[2] | output | VALID. Low during internal cycles and halt. |
| uio[3] | output | FIRST. High on a header beat. |
| uio[4] | output | READ. High only for the incoming payload of a read. |
| uio[5] | output | HALT. Stays high until reset, including on trap. |
| uio[6] | output | TRAP. High with HALT for a nonzero status. |
| uio[7] | output | FETCH. High with FIRST for an opcode fetch, low for immediates. |

The direction mask at the core is always 0xfc. Drive only bits 0 and 1 of the
bidirectional port. All signals are synchronous. A slow host can stop the
clock low and step it or insert READY-low wait cycles. Do not connect an
asynchronous READY directly to a free-running core. Provide setup and hold
time for every input. On reset the host must discard any partial transfer.
The core has no watchdog. If the host never asserts READY it waits forever.

## One transaction

There is one outstanding operation. While VALID is high and READY is low,
the core holds its outputs. Each row below represents one or more accepted
beats. There are no idle cycles between beats of the same transaction except
wait states. FIRST and READ are mutually exclusive.

| Beat | FIRST | READ | Driven by core on uo_out | Driven by host on ui_in |
|---|---|---|---|---|
| 0 | 1 | 0 | Header | ignored |
| 1–4 | 0 | 0 | Address, least significant byte first | ignored |
| 5 through 4+N, write | 0 | 0 | N data bytes, low first | ignored |
| 5 through 4+N, read | 0 | 1 | zero | N data bytes, low first |

Header bit 7 is 1 for a write and 0 for a read. Bits 6–4 hold N−1 and bits
3–0 select the address space. For example, on reset release the first
transaction transmits `70 00 00 00 00` and receives eight bytes, the entry
function index followed by the table size. A two-byte store to memory at
0x1234 of the value 0xabcd transmits `94 34 12 00 00 cd ab`.

Buffer each write until the final beat succeeds. Return FAULT if a record is
missing or an external resource fails. For a host call, stall the first
reply byte while computing the response. READY can stay high continuously
if the backing store can keep up, including the turnaround from the fourth
address byte to the first read byte.

![First boot read with eight inserted wait cycles](boot.svg)

The diagram uses the first transaction from `make replay`. Each column
shows the levels sampled on that rising edge, counting from the first
reset clock. At edge 6 the core is offering the header. The host accepts
it at edge 7. The eight data bytes accepted at edges 15 through 26 encode
entry function 1 and table length 1. The input bus can change freely on
wait cycles. The core holds the current request until acceptance.

## Address spaces

The address is an unsigned 32-bit **index** unless described as a byte
offset. Records are 64 bits unless a different width is stated. Bits above
an i32 or f32 value are zero. Numbers are raw two's-complement or IEEE 754
bit patterns. The store must isolate spaces, including the private stacks,
from linear memory.

| Tag | Name | Access | Contents |
|---|---|---|---|
| 0 | Boot | R/W | Index 0 holds entry function in bits 31–0 and table length in 63–32. Index 1 holds current pages in 31–0 and effective maximum pages in 63–32. A four-byte write to 1 changes only current pages. |
| 1 | Code | R | Byte offset into the original validated binary. Reads are 1, 4 or 8 bytes. |
| 2 | Values | R/W | One slot per argument, local or operand. Preload arguments starting at slot 0. |
| 3 | Control | R/W | Private frame and label stack, one slot per record. |
| 4 | Memory | R/W | Byte offset into linear memory. Transfers can be unaligned and 1, 2, 4 or 8 bytes. |
| 5 | Globals | R/W | Global index. Supply initial values and retain allowed mutations. |
| 6 | Functions | R | Descriptor by function index. Bits 31–0 are the byte PC after the local declarations, 47–32 the parameter count, 62–48 the declared local count excluding parameters, 63 the result count. PC zero denotes an external function. |
| 7 | Types | R | Four-byte canonical signature ID by module type index. |
| 8 | Table | R | Table slot. Low word is function index, high word canonical signature ID. An empty slot has low word 0xffffffff. |
| 9 | Blocks | R | Indexed by byte PC of block, loop or if. Low word is the PC immediately after its matching end. High word is the first instruction after else or the matching end opcode PC if there is no else. |
| 10 | Host | W then R | Function index. Write bits 15–0 give the first argument slot and 31–16 the exclusive end. Reply with result bits or zero for void. |

Canonical IDs must be identical exactly when parameter and result vectors
match. The core compares IDs on indirect calls after checking the index
and the null sentinel. The supplied loader builds the block map by scanning
instruction boundaries without modifying code. There is no runtime need
to decode instructions in the host.

For a module with no table or no memory, supply zero in the corresponding
boot fields. Pages are 65,536 bytes. Both counts can reach 65,536, so
retain **17** bits in each word. The effective maximum is the lesser of the
module maximum (65,536 if absent) and available backing capacity. Reserve
that capacity or use sparse zero-filled storage. A successful grow writes
the new count. Ensure newly visible memory reads as zero before acknowledging
that write. An excessive grow returns i32 −1 without a write. A transport
failure traps instead. Memory bounds use a widened address sum and the
last byte, including for unaligned stores.

## Lifecycle and host responsibilities

1. For verified boot, freeze the candidate and import catalog. Run the
   [evaluator](../boot/eval.wat) with its private pair store on tag 10.
   The [guard and station](../formal/station/README.md) select the
   permitted image and the meaning of the host operation. Apply the
   complete preparation result and revoke boot privileges before running
   a guest. For direct entry, the caller supplies the same validated
   guest records, including checked segments and initialized objects.
   The Python loader in `tools/sable.py` illustrates direct entry.
2. If the module declares a start function, boot it once with no arguments
   and wait for successful halt. A trap fails instantiation.
3. Set the entry index and preload argument slots in declaration order.
   Pulse reset and release it. Leave the module instance, globals and
   linear memory intact across invocations. Reset clears the execution
   registers. The external store retains its contents.
4. At successful halt, read slot 0 for a one-result function. Ignore stack
   contents for void functions and on traps. Earlier completed side effects
   survive a trap. Reset to invoke again.

A host import can inspect arguments in the value stack and operate on the
shared instance. The host must not overwrite live stack frames. For a call
to a different module instance the host can provide another execution
context. The reference simulator uses another instance of the same RTL
model. Host callbacks signal a trap with FAULT. The core re-reads the memory
limits after a host call. Each indirect call reads boot record 0 again for
the current table length. Return the updated length and table entries if
the host has grown the table during this invocation. Growing a table is an
embedding operation in 1.0. There is no guest table growth instruction.

Internally sp and cp point to the next free slots. A frame contains the
return PC in bits 31–0, saved values base fp in 47–32, result flag in 48
and previous control base bp in 63–49. A label contains a target PC in 31–0,
entry stack height in 47–32, loop flag in 48 and branch-result flag in 49.
The core preserves one branch value when needed and keeps a loop label
live on a backward branch. A branch to the implicit function label returns.

## Halt codes

| uo_out | Meaning |
|---|---|
| 0 | Successful return |
| 1 | unreachable |
| 2 | Integer division or remainder by zero |
| 3 | Signed division overflow |
| 4 | NaN or out-of-range float-to-integer truncation |
| 5 | Out-of-bounds memory access |
| 6 | Undefined or uninitialized table element |
| 7 | Indirect-call signature mismatch |
| 8 | Unknown opcode, bad reserved byte or other detected encoding fault |
| 9 | Value or control stack exhaustion or detected stack error |
| 10 | External bus or host fault |

Statuses 1–7 distinguish Wasm traps. Code 9 indicates an embedding
limit for a validated guest. Code 10 requires the controller's record
of the failed transaction to distinguish a host trap from a transport
fault. [The standalone service theorem](../formal/theories/BoardScope.v)
excludes 8 and 10 on its completed guest calls. It assumes the specified
store, including immutable code, valid metadata and a total host service.
A corrupted store can violate these assumptions.

Boot has its own phase and decision codes. For example, the evaluator
can return normally after detecting invalid guest bytes. Check the
controller's verdict before issuing the start or a call. The
[opcode and error index](opcodes.md) links the pin codes to proofs.
