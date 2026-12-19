# Sable C boot ROM

For the loader whose compilation and execution are proved for arbitrary
candidate bytes, see the [verified evaluator](../formal/compiler/README.md).
It uses `eval.wasm`, `prepare.rom` and a private pair store. This page
describes the faster C path and its independent checks.

The same processor first runs [prepare.wasm](prepare.wasm) and then fetches
instructions from the original guest bytes. The boot module has no imports,
start function or host access. On the pin simulator, the store controller
switches the active address space and resets the engine between invocations.
The initial FPGA demonstration still stores one prepared application.

## Run and reproduce

From the repository root with Verilator, WABT and Python available, run

```sh
make sim
wat2wasm examples/factorial.wat -o build/factorial.wasm
python3 tools/run.py --boot build/factorial.wasm fac 10 --seed 77
make boot-test
make boot-spec CORE=/path/to/spec/test/core
```

The first example returns 3,628,800. The implementation is opt-in via
`--boot` or `Simulator(boot=True)`. The default simulator keeps the
WABT/Python loader for independent comparison. Plain `--boot` needs no
host-side decoder. The optional [checked mode](../formal/checker/README.md)
independently verifies the loader's report before publishing any effects. WABT still translates
WAST to test binaries and handles quoted text assertions in the WG suite.
The boot path checks malformed and invalid **binary** assertions separately.
Each invocation has a simulation watchdog. Increase `--limit` for large
binaries. A timeout is an external stop, never a validation result.

The freestanding [source](prepare.c) uses only integer operations. The
reviewed image was built using Debian Clang and wasm-ld 19.1.7 with
`-mcpu=mvp` and no standard library. Replay it with

```sh
make boot-check CLANG=clang-19
make rocq-boot
```

The latter needs the [locked proof switch](../formal/README.md).
`make boot-build` writes only to `build/boot`. When intentionally changing
the ROM, review the binary, descriptors and decoder coverage, then use
`make boot-update` and update the reviewed descriptor digest in
[the controller](../tools/boot.py). The descriptor also names the exact
bytecode digest. A mismatch blocks boot and the proof embedding.

## Store protocol

Each generation begins with a fresh, private 128-page memory. Four
immutable exported address globals locate the two input buffers, report
and staging area. The store copies a snapshot of the candidate bytes and
the external namespace, denies writes to either entire input range and
denies growth and mailbox traffic. This closed-module interface needs no
special host call or guest privilege. A conforming external store must
exclude concurrent host mutations during preparation and guarantee
reliable atomic transfers. Objects are shared again after commit.

1. The controller calls `prepare(binary_length, host_count, catalog_length)`
   with three i32s. The first pass consumes the binary grammar. The second
   checks declarations, type and control stacks, block targets and constants.
   The loader compares UTF-8 names byte for byte, checks host type and
   limits, resolves immutable imports and computes all segment destinations.
2. The import catalog begins with 36-byte rows followed by raw names and
   parameter types. Each row contains nine little-endian words. The first
   four are two offset/length pairs for the module and field names. Next
   come kind and four payload words. Functions use a parameter slice and
   one result byte or 0x40. Memories and tables use current size, maximum
   presence and maximum. Globals use type, mutability and two value words.
   Each row indexes the original host object, preserving identity.
3. Success returns the record count and seals five little-endian words
   in the report. They contain 0x314c4253, a reserved word, count, start
   index or 0xffffffff and candidate length. Failure records a reason
   and byte position and executes `unreachable`. The controller accepts
   a rejection only on that trap with a recognized failure code.
4. The controller revokes the boot bus even on failure. It reads only
   sealed records from a completed generation and resolves slices against
   the immutable candidate. It checks all addresses and objects before
   applying any shared segment in program order. It gives the guest
   fresh stacks, invokes the optional start once and publishes exports
   only on success. A trapping start keeps prior shared effects. The
   loader and guest have disjoint address spaces. The guest cannot regain
   boot access by choosing a host name.

Each staging record has a tag and five little-endian u32 words. Unused
words are zero. A host index of 0xffffffff denotes a new object.

| Tag | Payload in order |
|---|---|
| 1 | Parameter offset, count, result type or 0x40, structural signature ID |
| 2 | Type index, entry PC, local count, host index |
| 3, 4 | Table or memory size, maximum presence, maximum, host index |
| 5 | Global type, mutability, low bits, high bits, host index |
| 6 | Name offset, length, export kind, object index |
| 7 | Opening PC, PC after end, first else instruction or end PC |
| 8 | Memory destination, source offset, byte count |
| 9 | Table destination, function index |

## Bounds and failure behavior

Each input buffer is at most 1 MiB. The ROM supports 16,384 entries per
type, function, global, import, export or segment array and 16,384 local
groups per function. There are 65,536 element indices, 65,536 staging
records, 65,536 validation operand slots and 32,768 control frames
including the function label. Hardware descriptors allow 65,535
parameters and 32,767 nonparameter locals. A module can exceed these
resources independently of its validity. Linear memory uses sparse
storage and can reach 65,536 pages. The boot workspace is separate.

Readers advance on every byte. Unsigned and signed groups are limited
to five or ten bytes. Validation iterates over finite sections, bodies,
index vectors and stack frames without recursion into guest functions.
Type interning, duplicate exports and name matching use bounded linear
searches. They can be expensive for adversarial inputs. A formal cycle
bound for all candidates remains open.

| Stage | Outcome in the simulator |
|---|---|
| Malformed grammar or encoding | `Malformed` |
| Invalid module | `Invalid` |
| Unresolved or incompatible import | `Unlinked` |
| Out-of-bounds segment | `SegmentBounds` |
| Workspace or image capacity | `Capacity` |
| Invalid transport, ROM or staging | `StorageFault` |
| Start failure | `StartTrap` with original status |

## Evidence boundary

[`BootInstance.checked_boot`](../formal/theories/BootInstance.v) derives
a closed WasmCert module from the literal ROM bytes, checks the supplied
records, proves relational typing and instantiation, and proves exported
function lookup in the resulting store. This uses a separate restricted
Rocq decoder for the opcodes and section shapes in this ROM. It does not
use WasmCert's experimental binary parser. The proof concerns the exact
compiled bytes. The C source and Clang are regeneration aids.

The general behavior of this program on arbitrary inputs, the normative
correctness of the decoder, the Python store, the physical image selection
and the CPU's execution refinement remain distinct obligations. The ROM
digest, file-to-literal embedding, controller implementation and test setup
are external trust boundaries. See [boot tests](../test/boot_test.py).
