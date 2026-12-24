# Checking the SKY 27a release record

Run `make release-evidence` with Python 3.11 or later at the repository root.
It reads [the index](evidence.json) and [the logs](evidence.tar.xz).
The `wafer-sky27a-1` record pairs 920 inputs at their current paths with
60 logs and reports for `tt_um_wasm1_wafer`. Use `make rocq-wafer` for a
fresh kernel replay of the main theorem.

The source inventory includes the [GDS](../gds/tt_um_wasm1_wafer.gds),
[LEF](../lef/tt_um_wasm1_wafer.lef), [powered netlist](../gl/tt_um_wasm1_wafer.v),
[format 2 manifest](route.json) and [route archive](route.zip). The
checker verifies each file against the inventory and checks all 72
individual view and report hashes in the manifest. The ZIP must contain
exactly the other 69 files. A duplicate copy of any standalone file fails
the check.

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
inputs. The WG [manifest](../../../formal/corpus/manifest.json) identifies the upstream
scripts and binary preparation records. The proof checker and supporting
scripts are themselves included in the input inventory.

The record check does not run Rocq or authenticate the producer of the
index. A modified index can describe an entirely different set of results.
Use a trusted revision and replay in a fresh checkout to establish the
theorems. To check a previous record, use the checker in the same revision.

## Reproducing the checks

The clean proof build uses the [pinned sources](../../../formal/README.md) and the
[packaged route](README.md). It rebuilds Kôika, WasmCert and CaDiCaL
from source in a fresh checkout with no compiled proof objects.
The processor simulations and compiler proofs are independent checks.

The record contains the 13 SAT logs and the results of 13 deliberate faults.
The four processor monitors read `src/wafer.v`. The nine arithmetic
monitors read `formal/rtl/numeric_test.v`. Their 229 assertions include
the 24 instruction checks now in `test/protocol.v`. The optional
comparison with Git history is outside the release checks.

One machine with 32 vCPUs and 64 GiB of RAM ran the proofs, simulations
and physical checks against the inputs identified by `input_digest` in
the [index](evidence.json). The [route manifest](route.json) retains
the provenance of the layout made at `68e930d`. We reused that layout.
The main proof reads the powered netlist and GDS. The gate suites read
the unpowered netlist from the same layout run.

The simulator, private store, receipt checker, RTL and firmware digests
appear in `results/tree-pins.txt`. See `results/tools.txt` for the
tool versions, input checks and replay groups. The
[cost breakdown](../../../docs/results.md#replay-costs-and-coverage)
lists the required declarations and assumption reports for each proof.

After setting `PDK_ROOT` and `CORE` as described in the
[verification guide](../../../docs/verification.md), run these commands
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
netlist=build/rocq/release/layout/nl/tt_um_wasm1_wafer.nl.v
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
guest at the pins. The [results](../../../docs/results.md) explain the
different boot costs and the frozen-catalog measurements.

### Clocking the evaluator at the gates

To run the evaluator through every pin clock, use a small binary.
With the toolchain above, this example needs no WG inputs. It checks
the receipt as well as comparing all 24 output and enable bits of the
RTL against the routed gate simulation.

```sh
make release-files sim tree-store boot-checker
netlist=build/rocq/release/layout/nl/tt_um_wasm1_wafer.nl.v
make gate-sim UNPOWERED="$netlist"
wat2wasm formal/pilot/add.wat -o build/add.wasm
python3 tools/run.py --tree-boot --checked-boot --gates build/add.wasm add
```

Expect 42, 1,429,500,690 clocks in all and 1,429,500,403 loader
clocks. The [pin driver](../../../test/pins.cpp) adds one clock per
invocation relative to the active counts in `tests/candidate.json`.
Allow several hours on a workstation. Use the storage-only test
`python3 tools/treeboot.py build/add.wasm` to check the operation
count quickly.

For the two rejection cases, `results/tree-pins.txt` contains the
Python commands and the exact module bytes. One case matches
[`BootCases.extension`](../../../formal/theories/BootCases.v). The other has a
well-typed operand and result stack when sign-extension instructions
are enabled. Both contain opcode `0xc0`, outside the 2019 binary
grammar. The tests require the malformed verdict and zero guest
fetches. They cover both the faster loader and the evaluator. WABT
1.0.36 accepted the second binary with its default features. Running
`wasm-validate --disable-sign-extension` on the same bytes reported
the unexpected opcode.

## Inspect individual logs

```sh
tar -tJf targets/sky27a/rocq/evidence.tar.xz
tar -xOJf targets/sky27a/rocq/evidence.tar.xz results/resources.txt
tar -xOJf targets/sky27a/rocq/evidence.tar.xz sat/protocol.log | tail
tar -xOJf targets/sky27a/rocq/evidence.tar.xz sat/mutations.log
tar -xOJf targets/sky27a/rocq/evidence.tar.xz tests/Candidate.v
tar -xOJf targets/sky27a/rocq/evidence.tar.xz tests/candidate.json
tar -xOJf targets/sky27a/rocq/evidence.tar.xz tests/tree-gates.json
tar -xOJf targets/sky27a/rocq/evidence.tar.xz results/tree-pins.txt
tar -xOJf targets/sky27a/rocq/evidence.tar.xz replay/wafer.log | tail
```

The replay files span several large dependencies. A log contains the
names checked by `coqchk`. It does not embed the compiled proof objects.
The [build instructions](../../../formal/README.md) describe reconstruction from source,
including solver proposals and locally generated proof objects.

The three gate reports match the corresponding RTL reports byte for byte.

`make release-evidence` checks the log digests and the complete reports.

The [extracted evaluator sweep](../../../formal/corpus/tree_profile.py) reconstructs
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

Stage or commit all input changes first. The checker lists files from
the Git index and hashes their working copies. Outside a Git checkout,
it can verify the files named in the record, but cannot compare that
list to tracked files. To lock the inputs before building, run

```sh
python3 targets/sky27a/rocq/evidence.py --lock build/review/inputs.json
```

Rebuild against the pinned toolchain, library, and WG corpus. Stage the
following outputs under `build/review`. Keep logs as plain text. Decompress
the gzip logs from the corpus commands. Use `replay/wafer.log` and
`assumptions/wafer.log` for the main proof. Preserve the other filenames
in the archive. The receipt replay can use one `replay/corpus-*.log` per
shard group. The checker expects all shards including the imported cases.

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
from targets.sky27a.rocq.evidence import SAT
for name in [*SAT, "mutations"]:
    target = "formal" if name == "protocol" else name.replace("_", "-")
    copyfile(Path("build") / (target + ".log"), Path("build/review/sat") / (name + ".log"))
PY
```

Keep the JSON file from the timing command as `results/resources.txt`.
Use the [extracted controller sweep](../../../formal/corpus/arena.md#splitting-the-extracted-service-test)
to produce `tests/indexed.jsonl`. The checker compares the whole file with
the independent C++ store measurements. It also checks the set of legal
opcodes, every script's result, station coverage and representative
success lines from the physical and simulation logs.

Validate and package into a staging directory before review.

```sh
python3 targets/sky27a/rocq/evidence.py --pack build/review --output build/proposed
python3 targets/sky27a/rocq/evidence.py --output build/proposed
```

The archiver orders its inputs, uses fixed tar headers and compares the
initial input lock to the current source inventory. The logs themselves
include paths and runtimes, so a fresh proof run can have a different
archive hash. Review all changes, including the theorem statements,
audited assumptions and input provenance, before publishing a new pair.
