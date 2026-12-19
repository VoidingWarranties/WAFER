# Checking the boot receipt

A controller can withhold all effects until a second implementation agrees
with the executing loader. The two inputs are the sealed byte strings for the
guest and its import catalog. The outputs are the actual halt status, return
slot, 20-byte report and, on success, the exact journal. Every consumed word
must agree, including the original source offsets, local counts, first-match
import slots, raw global bits, block targets, exports, segment order and
optional start index. A late failure discards the whole staged journal.

## Reproduce

Use the [proof environment](../README.md), the Verilator test setup and Linux
`prlimit` from util-linux. Run these commands at the repository root.

```sh
make rocq-receipt
make boot-cert-test
make boot-cert-spec CORE=/path/to/spec/test/core
wat2wasm examples/factorial.wat -o build/factorial.wasm
python3 tools/run.py --checked-boot build/factorial.wasm fac 10
```

`--checked-boot` includes the same loader and the same pin protocol as
`--boot`. It adds a host check before the first shared write, start call or
export. It is opt-in. Python callers can select `Simulator(checked_boot=True)`.
Unavailable checkers, malformed responses, checker crashes, timeouts and
disagreement abort the generation with a storage fault. No fallback approves
a candidate. The checker runs in a separate process with a 30 s timeout,
1 GiB address space and 256 MiB stack. These are admission limits of the
test controller. They are independent of the processor's limits.

## Theorems and boundaries

* `Claims.linking` preserves first-match resolution and store addresses
  even if several names refer to one object. The external store must supply
  a faithful catalog and maintain its identity and current values.
* `Compact.checked` proves that checking segment endpoints with dimensions
  alone gives the same answer as allocating WasmCert memories and tables.
  `Compact.decides` covers both directions and all five reference outcomes
  for rejection, including the local-count limit.
* `Journal.same_blocks` shows that sorting by end offset preserves the
  source map. `Journal.unique` proves row boundaries are unambiguous.
  `Receipt.prepared` and `Receipt.rejected` characterize agreement in terms
  of WasmCert typing, linking, instantiation and the source grammar.
* `CaptureLog.memory` connects little-endian bytes to a direct read of the
  final machine snapshot. `CaptureLog.bounded` bounds the transfer.
  `CaptureLog.all_records` accounts for every journal word.

The theorems check the Gallina algorithm. Runtime use additionally trusts
OCaml extraction, Zarith, the compiler, the transport and the controller.
The extraction uses arbitrary precision for all three integer types. The
kernel does not rely on a C or OCaml compiler to check the theorems.
The verifier need not trust the producer for the correctness of an approved
receipt. It cannot force the producer to return. A mismatch, including a
claim of workspace exhaustion beyond the proved local-count case, does not
establish a Wasm error. A separate total-correctness proof of the compiled
boot module would be needed to guarantee agreement for all inputs.

## Transport

Each checker invocation reads exactly one message from stdin. Five little
endian unsigned 32-bit words carry candidate length, catalog count, catalog
length, halt status and journal byte length. An unsigned 64-bit word carries
the result slot (ignored on trap). The remaining fields are the candidate,
catalog, report and journal in that order. A trapped producer supplies no
journal. The checker prints one decimal integer and a newline. Zero denies
the transaction. One admits the journal. Two through six confirm the five
rejection classes in the order of the boot ABI. Only one allows handoff.
