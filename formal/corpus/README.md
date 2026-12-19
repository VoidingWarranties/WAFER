# Certificates for concrete binaries

For the boot path with a universal proof, use [the evaluator
certificates](arena.md). Those checks run through the physical macro
and include exact bounds for the indexed heap. The commands below
target the faster C loader with a verified receipt check.

An individual proof starts at the frozen loader's public input. It specifies the original bytes, catalog bytes and count, loader clock count, and decision. For a prepared module with an empty catalog, it also specifies an ordered conversation. Each observation contains the export name as bytes and the argument bits, or the mandatory start action, the active clock count, the status byte and the exact optional result bits.

## One candidate

Use the locked proof environment and PDK described in the [proof guide](../README.md). From the project root, run

```sh
wat2wasm formal/pilot/add.wat -o /tmp/add.wasm
make rocq-attest CERT_INPUT=/tmp/add.wasm CERT_CALLS='[["add"]]'
```

Omit calls for a rejection proof or to exercise initialization alone. For arguments use unsigned JSON integers, for example `[["inc",40],["inc",2]]`. The runner preserves state across calls. A name may include an escaped NUL. This path uses an empty host catalog. A watchdog timeout, failure to obtain a certified receipt, unexpected host event, or a call after unsuccessful initialization stops certificate generation. Timings exclude the reset edges and include the final sample of the halt status.

The proposal in `build/certificate/LocalProof.json` is for inspection. Read `LocalProof.v` in the same directory for the propositions. The loader decision is 1 for a sealed preparation, 2 for malformed bytes, 3 for invalid code, 4 for unresolved imports, 5 for segment bounds, and 6 for the configured local limit. The other status codes belong to individual invocations. A successful proof of a trap or a rejection records that precise outcome.

## One program with imports

Use the same [standalone runner](../station/README.md) for a catalog
snapshot, including the zero-object case. For example, run

```sh
PYTHONPATH=tools:test:formal/corpus python3 formal/station/fixtures.py --out build/fixtures
make rocq-host-attest CERT_INPUT=build/fixtures/aliases.wasm \
  CERT_CATALOG=build/fixtures/aliases.catalog CERT_COUNT=2 \
  CERT_CALLS='[["next"],["stop",255],["read"]]'
```

The runner proposes the outcome of each turn, including the mandatory
start when present. Rocq recomputes the boot, the tag-selected memory
and all invocations. It checks the typed callback history at every turn.
The proof includes the publication state and excludes any calls after a
trapping start. Leave the call list empty for rejection or a failing
start. This command covers normal results and traps through status 7.
It refuses to present timeout, stack exhaustion, service failure or
monitor disagreement as a language-level result.

## Why the replay is short enough to check

* `Burst.sound` proves the individual ready edges of a packet can be composed. The byte protocol, address, direction, read snapshot and write commit point are preserved. The replay retains the full active clock count.
* `QuickClock.schedule` projects a faster register representation to the same generated Kôika update. `QuickClock.execute` proves the equality of each next state. A fresh copy of the 38-entry register array at each internal step cuts the VM's persistent array history.
* `Rapid.refine` connects a successful run to the packet proof. `RapidBoot.certify` proves that the loader ran on those bytes, ended at the claimed clock and produced the claimed nonzero independently checked receipt. The verifier rebuilds both the loader memory and the independent verdict.
* `RapidCalls.replay` resolves each entry from its name or start section, checks raw argument types, executes it and carries its store forward. `RapidCalls.witnesses` supplies both the timed calls and `StationWire.exercises`. The latter includes a connected guard and gate trace, and the semantic result for regular service schedules. See the [station contract](../station/README.md) for progress and resource assumptions.

This is a concrete trace proof. Arbitrary binaries still need the general supervisor and installation theorems. A replay does not establish a worst-case running time or completeness of the compiled producer on other inputs. The scheduler, Python proposer and read-only array elaborator are outside the logic. Check the supplied inputs as well as replaying the resulting terms.

## Working group inputs

Use the Core 1.0 test suite at the revision in the [project guide](../../README.md) and WABT 1.0.36. The small [hints file](hints.jsonl) contains proposed timings, observed values and serialized import catalogs. The [manifest](manifest.json) binds the WAST sources, reconstructed binary cases, certificate statements and byte arrays. A fresh reconstruction checks all those digests and the expected action counts. To reconstruct, compile, audit and recheck the proofs use

```sh
make rocq-corpus CORE=/path/to/spec/test/core JOBS=1
```

This is an extended run. To run a subset after building `make rocq-rapid`, use

```sh
PYTHONPATH=tools:test python3 formal/corpus/suite.py "$CORE"
PYTHONPATH=tools:test python3 formal/corpus/host_suite.py "$CORE"
python3 formal/corpus/prove.py --hosted table_negative wide
```

The stages `--stage build`, `--stage audit` and `--stage replay` separate compilation, assumption reporting and independent rechecking. They can operate on specified groups in manifest order. Check the full manifest when making a coverage claim. `make corpus-capture CORE=...` intentionally regenerates the proposals from the pin simulator and the extracted runner. Review changes to the proposals and both manifests.

All 2,527 binary preparations are represented, including repeated binaries and import snapshots. The guest propositions cover 16,178 independent export calls and three starts. Each guest sequence uses its own persistent instance. A snapshot can justify preparing a module without being enough to replay an imported function or another instance's writes. The text parser, registrations, global observations and actions involving sharing or imports have separate simulation evidence. The loader and guest timestamps here are for these specific snapshots and requests. The full simulator can provide a larger ambient catalog.

The additional [hosted evidence](hosted.json) uses exactly the same 162
nonempty catalog snapshots, covering 84 published instances, one trapping
start, 63 link failures and 14 segment failures. The transcripts contain
four starts, 35 export calls and 17 callbacks. The [second manifest](hosted-manifest.json)
ties each set of observations to the first manifest. `TagBatch.certify`
requires the corresponding loader proof and checks whether each snapshot
is empty before selecting its proof. Each successful session includes the
publication bit and the entire typed callback history at every boundary.

The runner starts each snapshot with fresh storage and uses the documented
echo service. This covers the independent `spectest` actions and the
registered i64 identity call in `imports.wast`. It leaves 55 commands with
catalog-bearing instances to the separate multi-instance tests. These need
additional active instances, pre-existing storage or direct global reads.
Use `--hosted` for all three stages, as the make target does.
The [shared-store proofs](shared.md) include the other 55 commands,
the calls after sharing, all registrations and the direct global reads.
Their [index](coverage.json) distinguishes overlap from additional coverage.

The loop proof in [Spin](../theories/Spin.v) uses a different certificate. After a finite prefix, every period returns to the same registers, link and extensionally equal store. Induction gives arbitrarily long finite observations and excludes an eventual halt. [RapidEdges](../theories/RapidEdges.v) covers the address limits, growth and selected failures separately.
