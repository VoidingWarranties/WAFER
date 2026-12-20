# Concrete proofs for the verified evaluator

[The release theorem](../release/theorem.md) handles arbitrary byte
sequences within the input bounds. A concrete certificate adds exact
times, acceptance or a named refusal, and a schedule of calls with
expected outputs. It binds the finite evaluator heap and the physical
macro to one run. Neither a log from an emulator nor a compiler
transcript suffices for that check.

## Try one candidate

Use [the pinned toolchain](../README.md), PDK, WABT and C++ compiler.
For a function returning 42, run these commands from the project root.

```sh
wat2wasm formal/pilot/add.wat -o /tmp/add.wasm
make rocq-tree-attest CERT_INPUT=/tmp/add.wasm CERT_CALLS='[["add"]]'
```

Inspect `build/tree-certificate/Candidate.json`, `Candidate.v`,
`assumptions.log` and `replay.log` together. Check the input and catalog
digests against your files. The goal `routed` combines the [physical
proof](../theories/MetalProof.v), firmware, guard and your particular
session on one floorplan. `session` is useful when reasoning directly
about an allowed contact relation. The example has 2,030,540 private
storage operations, 1,429,500,402 active boot clocks and 286 guest
clocks. A different binary for the same source may have different costs.

To supply a nonempty catalog, use both `CERT_CATALOG` and `CERT_COUNT`.
For example, the [aliases fixture](../../examples/aliases.wat) imports
the same mutable global twice and a separate global with the same
initial value. The last call observes the write made before a trap.

```sh
PYTHONPATH=tools:test:formal/corpus python3 formal/station/fixtures.py --out build/fixtures
make rocq-tree-attest CERT_INPUT=build/fixtures/aliases.wasm \
    CERT_CATALOG=build/fixtures/aliases.catalog CERT_COUNT=2 \
    CERT_CALLS='[["next"],["stop",255],["read"]]'
```

Use a JSON list of calls. The first element in each call is a UTF-8
export name. The remaining elements are unsigned raw argument bits.
The service inserts a mandatory start before any exports. Omit
`CERT_CALLS` to check a rejected module or a trapping start. `trial`
contains the verdict number, with 1 for admission, 2 for malformed
bytes, 3 for invalid code, 4 for linking failure, 5 for segment bounds
and 6 for the workspace limit. Each turn has its own
[halt status](../../docs/opcodes.md) and its cumulative history of
typed callback arguments.

The proposal uses the C++ tree service to suggest the budget and the
faster [station](../station/README.md) to suggest guest observations.
Their implementations can fail to supply a proposal. This command targets
the standalone service, ordinary finite calls and traps. It can stop
on exhaustion, a malformed catalog, differing host policies, a timeout
or two implementations disagreeing. A refusal to issue a certificate
gives no conclusion about the input. For the rules on shared objects
and host calls see [the other client](../release/theorem.md).

## What the kernel checks

1. [`ArenaSeed`](../theories/ArenaSeed.v) rebuilds the ROM, byte
   cache, source and catalog in an indexed bank. [`ArenaTrial.image`](../theories/ArenaTrial.v)
   checks the immutable program against the one in the boot proof.
2. [`ArenaMark`](../theories/ArenaMark.v) traces the live graph.
   [`ArenaCopy`](../theories/ArenaCopy.v) relates compaction of the
   dense array and rewriting of the roots to the indexed reference
   heap. Each allocation uses all roots live at that point.
   [`ArenaAlloc.trigger`](../theories/ArenaAlloc.v) proves that the
   collector runs at exactly the reference boundaries. The checker
   tests whether the low 16 bits are zero. [`ArenaWord.low16`](../theories/ArenaWord.v)
   relates the mask to the reference remainder modulo 65,536 using
   the existing bitwise operation contracts.
3. [`ArenaProof.bounded`](../theories/ArenaProof.v) shows that success
   of the fast checker gives a reference run with that exact count.
   It accounts for the intermediate states between the checker's steps.
   [`ArenaWord`](../theories/ArenaWord.v) and
   [`ArenaLink`](../theories/ArenaLink.v) justify native index and
   counter arithmetic. The production profile has 8,388,608 slots
   per bank. The checker uses a separate primitive array for proof
   evaluation. Its length is limited to 4,194,303. The WG driver uses
   at most 1,048,576 entries. It checks the stack height and operation
   counter before executing each group of steps. The additional limits
   only restrict the certificates this implementation can issue.
4. [`ArenaTrial.replay`](../theories/ArenaTrial.v) connects that run
   to `242 + 704 × operations` active boot clocks. The controller must
   receive enough service opportunities. There is no upper bound on
   time spent waiting for a device. The proof covers any initial
   register and guard state and exhibits an always-ready schedule.
   The independent decision check establishes the claimed phase from
   the candidate bytes. The evaluation monitor checks progress and
   space without using the suggested phase to steer execution.
5. [`ArenaGuest.replay`](../theories/ArenaGuest.v) runs the guest
   against persistent storage with callbacks. It checks start order,
   the export names, arguments, return bits, statuses, active clocks
   and service events. A trapping start prevents later calls. The
   corpus includes stack exhaustion, with its own prefix semantics.
6. [`ArenaPanel.route`](../theories/ArenaPanel.v) gives a physical
   witness on the archived macro for each pair of inputs and replies,
   from cold start to the last turn. A rejected candidate has no grant.
   The proof includes the publication state, legal effects and Wasm
   reductions under the conditions in [the integrated theorem](../release/theorem.md).
   Independent instances can use different schedules and initial states.

## Working group certificates

`make rocq-profiles CORE=/path/to/spec/test/core` reconstructs all 20
groups, compiles the statements, audits assumptions and runs a recursive
`coqchk` on `Profile.Scenario`. Use WABT 1.0.36 and the exact
[WG 1.0 revision](../../README.md). This is an extended computation.
After building `ArenaPanel.vo`, use individual stages to inspect a run.

```sh
export PYTHONPATH=tools:test
python3 formal/corpus/arena.py "$CORE" --generate
python3 formal/corpus/arena.py "$CORE" --stage build set04
python3 formal/corpus/arena.py "$CORE" --stage guests set04
```

The stages `verdicts`, `sessions`, `audit` and `replay` require all
earlier groups. The generator verifies the original source digests,
the reconstructed binaries and import snapshots, the private operation
[counts](tree.jsonl), the [call proposals](hosted.json) and the
[proof input manifest](arena.json). `Time*.v` checks time and space.
`Visit*.v` checks the guest observations conditional on a valid
classification. `Verdicts.v` supplies all classifications. For some
out-of-range indices it uses lazy reduction to avoid allocating a
multi-billion-element unary natural. `Scenario.v` joins the checks,
counts the outcomes and applies the release theorem.

The input set has 2,527 preparations. Its 782 admissions, 661 malformed
binaries, 989 validation failures, 63 link failures and 32 segment
failures account for all cases. The timing proposals sum to
11,723,780,526,414 active boot clocks. The guest proposals have 16,213
invocations, seven starts, 17 callbacks and 620,481,293 active clocks,
including 15 stack exhaustions. This workload uses one import snapshot
per preparation. [Shared scripts](shared.md) supply the other
interactions. The live-catalog simulation and the [command index](coverage.json)
separately cover original script ordering, overlap, text-only commands
and assertions. A WAST parser, shell harness and source-to-byte mapping
still need independent review. The kernel's input is the binary.

### Splitting the extracted service test

The executable check `make tree-station-sweep CORE=...` compares the
extracted indexed store to the C++ model and verifies the receipt from
each binary. It can also be divided into disjoint batches. Build
`tree-station tree-store boot-checker tree-lint` first. From the root,
with `CORE` set to the WG tests directory, run

```sh
export PYTHONPATH=tools:test:board
python3 formal/corpus/tree_profile.py "$CORE" --indexed --span address if
python3 formal/corpus/tree_profile.py "$CORE" --indexed --span imports select
python3 formal/corpus/tree_profile.py "$CORE" --indexed --span skip-stack-guard-page utf8-invalid-encoding
python3 formal/corpus/tree_profile.py "$CORE" --combine \
    build/corpus/indexed-address-if.jsonl build/corpus/indexed-imports-select.jsonl \
    build/corpus/indexed-skip-stack-guard-page-utf8-invalid-encoding.jsonl
cmp formal/corpus/tree.jsonl build/corpus/combined.jsonl
```

The endpoints include both named scripts. The batches can run concurrently.
Each row is compared as it is generated. The final command to `tree_profile.py`
checks that every binary is represented exactly once, in the reconstructed
test inventory, with the expected measurements and overall digest. It
combines recorded observations. It does not re-run the controller or
replace `coqchk`.
