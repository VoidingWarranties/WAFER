# Checking the release record

Run `make release-evidence` with Python 3.11 or later at the repository root.
It reads [the index](evidence.json) and [the logs](evidence.tar.xz).
The check covers three questions.

* Do the files in this checkout still match the inputs under review?
* Do the archived reports agree on test counts, coverage and outcomes?
* Do the replay logs contain the required declarations and finish with success?
  Do the printed assumptions agree with the reviewed inventories?

The index uses SHA-256. It covers the processor and generated Verilog,
constraints, routes, firmware, board vectors, proof sources, certificates
stored in the repository, and regression sources. The route has its own
[manifest](route.json), covering the members of the package and the PDK
inputs. The WG [manifest](../corpus/manifest.json) identifies the upstream
scripts and binary preparation records. The proof checker and supporting
scripts are themselves included in the input inventory.

The logs record one build. Verification of these records does not run
Rocq or authenticate the producer of the index. Use a trusted revision
and replay in a fresh checkout to establish the theorems. A modified
index can describe an entirely different set of results. After a change,
the previous record is historical evidence only.

## Reproducing the checks

The clean proof build uses the [pinned sources](../README.md) and the
[packaged route](README.md). It rebuilds Kôika, WasmCert and CaDiCaL
from source in a fresh checkout with no compiled proof objects.
The processor simulations and compiler proofs are independent checks.

The [input list](evidence.json) identifies 917 files. The archive records
the following revisions in `results/tools.txt`.

* The parallel RTL runs used the WG runner at `1352ead`. The simulator
  binary for the routed gates also matched a separate build from the
  package byte for byte.
* Six inputs changed between `1352ead` and `1b477c1`. These affect the
  proof of the collector threshold, the single-candidate proof generator
  and the archive checks.
* The clean proof build uses `ecaa827`. Its only change from `1b477c1` is the
  [receipt corpus reporter](../corpus/prove.py), which runs separately
  from `rocq-sable`. It imports `RapidCalls` before printing assumptions
  so that Coq qualifies names as it does in the other audits. The
  archive includes the diff, the 48 commands and their new reports.
  The assumption inventory and proof terms are unchanged. All three
  revisions have identical simulator code, WG inputs, physical artifacts,
  processor, boot program and external services.

After setting `PDK_ROOT` and `CORE` as described in the
[verification guide](../../docs/verification.md), run these commands
from the root. Only the last two commands need the WG test files.

```sh
make release-evidence
make release-signoff
python3 formal/scripts/measure.py build/resources.json rocq-sable JOBS=1
wat2wasm formal/pilot/add.wat -o build/add.wasm
make rocq-tree-attest CERT_INPUT=build/add.wasm CERT_CALLS='[["add"]]'
make rocq-corpus rocq-profiles rocq-relay CORE="$CORE" JOBS=1
make station-spec tree-station-sweep CORE="$CORE"
```

To compare the same scripts on the processor and the routed gates,
select the netlist extracted by `release-signoff`. Otherwise the gate
targets use the local flow directory, which can contain a different run.

```sh
netlist=build/rocq/release/layout/nl/tt_um_wasm1_sable.nl.v
make spec boot-cert-spec tree-spec CORE="$CORE" WG_JOBS=3
make gate-spec boot-cert-gate-spec tree-gate-spec \
    CORE="$CORE" UNPOWERED="$netlist" WG_JOBS=3
for prefix in '' checked-boot- tree-; do
    cmp "build/${prefix}spec-report.json" "build/${prefix}gate-spec-report.json"
done
```

Each pair must agree byte for byte. Workers run different scripts.
They preserve the command order and shared store within a script.
The tree profile simulates the evaluator's store operations and clocks
the guest at the pins. The receipt profile clocks the faster loader and
guest at the pins. The [results](../../docs/results.md) explain the
different boot costs and the frozen-catalog measurements.

## Inspect individual logs

```sh
tar -tJf formal/release/evidence.tar.xz
tar -xOJf formal/release/evidence.tar.xz results/resources.txt
tar -xOJf formal/release/evidence.tar.xz tests/Candidate.v
tar -xOJf formal/release/evidence.tar.xz tests/candidate.json
tar -xOJf formal/release/evidence.tar.xz tests/tree-gates.json
tar -xOJf formal/release/evidence.tar.xz replay/sable.log | tail
```

The replay files span several large dependencies. A log contains the
names checked by `coqchk`. It does not embed the compiled proof objects.
The [build instructions](../README.md) describe reconstruction from source,
including solver proposals and locally generated proof objects.

For the addition example, compare `tests/add.wasm` with the bytes in
`tests/Candidate.v`. The file `tests/candidate.json` records the binary
and theorem digests and the proposed response. The six declarations in
`replay/candidate.log` check resource use, admission, the guest response,
the clock totals, and the session under the contact assumptions and on
the packaged layout. The assumption report for these proofs must match
the same inventory used for the universal theorem.

## Preparing a new record

Start with a clean, committed source tree. Outside a Git checkout, the
checker can verify the files named in the index, but cannot compare the
list to tracked files. To record a release, run

```sh
python3 formal/release/evidence.py --lock build/review/inputs.json
```

Rebuild against the pinned toolchain, library, and WG corpus. Stage the
following outputs under `build/review`. Keep logs as plain text. Decompress
the gzip logs from the corpus commands. Preserve the leaf filenames in
the current archive, or use a separate `replay/corpus-*.log` per shard
group. Different partitioning is allowed. The checker expects all
shards including the imported cases.

To measure the main build, use

```sh
python3 formal/scripts/measure.py build/resources.json rocq-sable JOBS=1
```

The record includes the exit status, elapsed and CPU times, and the
maximum resident size of a single child. Total memory across parallel
builds can be much larger.

The archived `corpus_transactions` object separately sums the successful
`Time` commands in the Coq logs for the WG modules. Each row gives the
number of commands, wall seconds, user CPU seconds and system CPU seconds.
The commands include evaluation and the kernel check at `Qed`. They
exclude loading libraries, compilation outside those commands and the
later `coqchk` pass. Several groups ran concurrently, so their wall times
overlap. The values describe this build on a shared machine.

| Directory | Data to include |
|---|---|
| `replay` | Recursive logs from `rocq-sable`, `rocq-tree-attest` on the addition example, `rocq-profiles`, `rocq-relay` and the receipt corpus with host transcripts |
| `assumptions` | Reports for the same builds, including the board, both guest clients, and the digital switch traces |
| `tests` | The pilot's `add.wasm`, `Candidate.v` and `candidate.json`, direct, receipt and evaluator-profile WG reports at RTL and routed gates, the extracted closed-module station report and the indexed measurements |
| `results` | Test summaries, prechecks, mutations, tool versions and resource measurements |

Keep the JSON file from the timing command as `results/resources.txt`.
Use the [extracted controller sweep](../corpus/arena.md#splitting-the-extracted-service-test)
to produce `tests/indexed.jsonl`. The checker compares the whole file with
the independent C++ store measurements. It also checks the set of legal
opcodes, every script's result, station coverage and representative
success lines from the physical and simulation logs.

Validate and package into a staging directory before review.

```sh
python3 formal/release/evidence.py --pack build/review --output build/proposed
python3 formal/release/evidence.py --output build/proposed
```

The archiver orders its inputs, uses fixed tar headers and compares the
initial input lock to the current source inventory. The logs themselves
include paths and runtimes, so a fresh proof run can have a different
archive hash. Review all changes, including the theorem statements,
audited assumptions and input provenance, before publishing a new pair.
