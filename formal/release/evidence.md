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

## Inspect individual logs

```sh
tar -tJf formal/release/evidence.tar.xz
tar -xOJf formal/release/evidence.tar.xz results/resources.txt
tar -xOJf formal/release/evidence.tar.xz tests/tree-gates.json
tar -xOJf formal/release/evidence.tar.xz replay/sable.log | tail
```

The replay files span several large dependencies. A log contains the
names checked by `coqchk`. It does not embed the compiled proof objects.
The [build instructions](../README.md) describe reconstruction from source,
including solver proposals and locally generated proof objects.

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
python3 formal/scripts/measure.py build/resources.json rocq-sable JOBS=2
```

The record includes the exit status, elapsed and CPU times, and the
maximum resident size of a single child. Total memory across parallel
builds can be much larger.

| Directory | Data to include |
|---|---|
| `replay` | Recursive logs from `rocq-sable`, `rocq-profiles`, `rocq-relay` and the receipt corpus with host transcripts |
| `assumptions` | Reports for the same builds, including the board, both guest clients, and the digital switch traces |
| `tests` | Direct, receipt and evaluator-profile WG reports at RTL and routed gates, the extracted closed-module station report and the indexed measurements |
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
