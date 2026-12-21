# Checking the release record

Run `make release-evidence` with Python 3.11 or later at the repository root.
It reads [the index](evidence.json) and [the logs](evidence.tar.xz).
The `sable-2` logs predate the WAFER rename. The original
[recorded inventory](https://github.com/VoidingWarranties/formal-wasm-asic/blob/a4978cd0d9221fdd20150cf92ac897c0f955b70c/formal/release/evidence.json)
has digest `recorded_input_digest`. The current `sources` and `input_digest`
pin the WAFER checkout separately. The archive remains byte-identical,
including the original theorem names, SAT paths and command lines.
The checker reports these runs as historical. Use `make rocq-wafer`
for a fresh kernel replay of the renamed sources.

The check covers three questions.

* Do the files in this checkout still match the inputs under review?
* Do the archived reports agree on test counts, coverage and outcomes?
  Did each SAT monitor read the expected generated RTL, check every
  assertion at each step and detect its injected fault?
* Do the replay logs contain the required declarations and finish with success?
  Do the printed assumptions agree with the reviewed inventories?

The index uses SHA-256. It covers the processor and generated Verilog,
constraints, routes, firmware, board vectors, proof sources, certificates
stored in the repository, and regression sources. The route has its own
[manifest](route.json), covering the members of the package and the PDK
inputs. The WG [manifest](../corpus/manifest.json) identifies the upstream
scripts and binary preparation records. The proof checker and supporting
scripts are themselves included in the input inventory.

The logs record the runs identified below. Verification of these records
does not run Rocq or authenticate the producer of the index. Use a trusted revision
and replay in a fresh checkout to establish the theorems. A modified
index can describe an entirely different set of results. After a change,
the previous record is historical evidence only.

Commit IDs in archived commands, paths and reports follow the rewritten
Git history. The archive and input digests reflect those updates. The
measurements and theorem results come from the original runs.

## Reproducing the checks

The clean proof build uses the [pinned sources](../README.md) and the
[packaged route](README.md). It rebuilds Kôika, WasmCert and CaDiCaL
from source in a fresh checkout with no compiled proof objects.
The processor simulations and compiler proofs are independent checks.

The [input list](evidence.json) identifies 913 files. The `sable-2` record
contains the 13 SAT logs and the results of 13 deliberate faults.
The four processor monitors read `src/sable.v`, now `src/wafer.v`. The nine arithmetic
monitors read `formal/rtl/numeric_test.v`. Their 229 assertions include
the 24 instruction checks now in `test/protocol.v`. The optional
comparison with Git history is outside the release checks.

The archived run used the Kôika rules, generated modules, WasmCert patches,
firmware, proof statements and physical inputs from `e71be05`.
The main proof and all three RTL suites ran on a machine with a
four-CPU quota. A second machine with 32 vCPUs and 64 GiB of RAM ran
the WG certificates, additional kernel replays and two of the gate
suites. Both machines used the same freshly compiled libraries.
We checked file digests on transfer, including the powered netlist
and GDS extracted from the packaged route. The local inventory also
checks the archive containing those two files.

The simulator, private store, receipt checker, RTL and firmware digests
appear in `results/tree-pins.txt`. See `results/tools.txt` for the
toolchain, division of work and provenance of the historical checkpoints.
The wall time of the main proof excludes the independent tests and
replays. The [cost breakdown](../../docs/results.md#replay-costs-and-coverage)
reports separate CPU measurements for the WG proof commands.

After setting `PDK_ROOT` and `CORE` as described in the
[verification guide](../../docs/verification.md), run these commands
from the root. Only the last two commands need the WG test files.

```sh
make release-evidence
make release-signoff
make mutations
python3 formal/scripts/measure.py build/resources.json rocq-wafer JOBS=1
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

### Clocking the evaluator at the gates

To run the evaluator through every pin clock, use a small binary.
With the toolchain above, this example needs no WG inputs. It checks
the receipt as well as comparing all 24 output and enable bits of the
RTL against the routed gate simulation.

```sh
make release-files sim tree-store boot-checker
netlist=build/rocq/release/layout/nl/tt_um_wasm1_sable.nl.v
make gate-sim UNPOWERED="$netlist"
wat2wasm formal/pilot/add.wat -o build/add.wasm
python3 tools/run.py --tree-boot --checked-boot --gates build/add.wasm add
```

Expect 42, 1,429,500,690 clocks in all and 1,429,500,403 loader
clocks. The [pin driver](../../test/pins.cpp) adds one clock per
invocation relative to the active counts in `tests/candidate.json`.
Allow several hours on a workstation. Use the storage-only test
`python3 tools/treeboot.py build/add.wasm` to check the operation
count quickly.

For the two rejection cases, `results/tree-pins.txt` contains the
Python commands and the exact module bytes. One case matches
[`BootCases.extension`](../theories/BootCases.v). The other has a
well-typed operand and result stack when sign-extension instructions
are enabled. Both contain opcode `0xc0`, outside the 2019 binary
grammar. The tests require the malformed verdict and zero guest
fetches. They cover both the faster loader and the evaluator. WABT
1.0.36 accepted the second binary with its default features. Running
`wasm-validate --disable-sign-extension` on the same bytes reported
the unexpected opcode.

## Inspect individual logs

```sh
tar -tJf formal/release/evidence.tar.xz
tar -xOJf formal/release/evidence.tar.xz results/resources.txt
tar -xOJf formal/release/evidence.tar.xz sat/protocol.log | tail
tar -xOJf formal/release/evidence.tar.xz sat/mutations.log
tar -xOJf formal/release/evidence.tar.xz tests/Candidate.v
tar -xOJf formal/release/evidence.tar.xz tests/candidate.json
tar -xOJf formal/release/evidence.tar.xz tests/tree-gates.json
tar -xOJf formal/release/evidence.tar.xz results/tree-pins.txt
tar -xOJf formal/release/evidence.tar.xz replay/sable.log | tail
```

The replay files span several large dependencies. A log contains the
names checked by `coqchk`. It does not embed the compiled proof objects.
The [build instructions](../README.md) describe reconstruction from source,
including solver proposals and locally generated proof objects.

The three refreshed gate reports match the corresponding RTL reports
byte for byte. The gate log also preserves 219 per-script checkpoints
from `e71be05` for comparison. These give individual CPU times and
clock counts for the same WG inputs and simulator. The observer in
`results/tools.txt` recorded them before the parallel runner merged
the results. Extract the historical records from the end of the log.

```sh
tar -xOJf formal/release/evidence.tar.xz results/gate-spec.txt | sed -n 's/^script //p'
```

`make release-evidence` checks the log digests and the complete reports.
The per-script checkpoints are additional records for review.

The [extracted evaluator sweep](../corpus/tree_profile.py) reconstructs
the file list and import catalogs. It checks the indexed service against
the frozen profile for all 2,527 binaries. See `results/tree-sessions.txt`
for the sweep and session tests, and `tests/indexed.jsonl` for the rows.
The profile, pin and publication tests in `results/tree-pins.txt` use
the final collection threshold of 65,536 slots.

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
the gzip logs from the corpus commands. Use `wafer.log` for the main replay and assumption report. Preserve the
other filenames in the current archive, or use a separate `replay/corpus-*.log` per shard
group. Different partitioning is allowed. The checker expects all
shards including the imported cases.

To measure the main build, use

```sh
python3 formal/scripts/measure.py build/resources.json rocq-wafer JOBS=1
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
| `replay` | Recursive logs from `rocq-wafer`, `rocq-tree-attest` on the addition example, `rocq-profiles`, `rocq-relay` and the receipt corpus with host transcripts |
| `assumptions` | Reports for the same builds, including the board, both guest clients, and the digital switch traces |
| `tests` | The pilot's `add.wasm`, `Candidate.v` and `candidate.json`, direct, receipt and evaluator-profile WG reports at RTL and routed gates, the extracted closed-module station report and the indexed measurements |
| `results` | Test summaries, prechecks, mutations, tool versions and resource measurements |
| `sat` | Log for each generated-RTL monitor plus the complete mutation results |

To collect the Yosys logs after `make mutations`, use the monitor names
from the evidence checker. The Makefile uses hyphens in targets and
reserves the log name `formal` for the protocol monitor.

```sh
mkdir -p build/review/sat
python3 - <<'PY'
from pathlib import Path
from shutil import copyfile
from formal.release.evidence import SAT
for name in [*SAT, "mutations"]:
    target = "formal" if name == "protocol" else name.replace("_", "-")
    copyfile(Path("build") / (target + ".log"), Path("build/review/sat") / (name + ".log"))
PY
```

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
