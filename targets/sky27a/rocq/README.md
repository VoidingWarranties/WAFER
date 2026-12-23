# SKY 27a end-to-end proof

The [GDS](../gds/tt_um_wasm1_wafer.gds) and [powered gate netlist](../gl/tt_um_wasm1_wafer.v)
are the physical proof inputs for the WAFER RTL at
`68e930de04c93624e316b0b3c0ccf7c4b154b8ce`. The
[LEF](../lef/tt_um_wasm1_wafer.lef) describes the macro boundary and pins.
The [manifest](route.json) records the original design inputs, tool revisions,
three PDK digests, the ZIP digest and all 72 individual file hashes.

In format 2 the three files above keep their logical `tt_submission/` names in
the manifest. The other 69 files live in [route.zip](route.zip), including
the independent KLayout export, the unpowered netlist, delays, parasitics
and reports. The macro has yet to be submitted or tested in silicon.

## Reproduction

From the repository root, `make -C targets/sky27a/rocq verify` checks the
record, `make -C targets/sky27a/rocq test` adds negative tests, and
`make -C targets/sky27a/rocq replay` rebuilds the proof with the pinned
toolchain. The original root commands below still work.

For the source inventory and archived build logs, see the
[release record](evidence.md). Run `make release-evidence` to check
the digests, the declaration lists and agreement of the reports.

From a fresh checkout, set `PDK_ROOT` to the parent of the pinned
`sky130A` PDK and follow [the switch instructions](../../../formal/README.md).
Use Python 3.11 or later. No reroute or access to the original run
directory is required.

For the [combined release theorem](../../../formal/release/theorem.md), use `make rocq-wafer`.
This includes the evaluated Wasm loader, indexed storage, firewall and
the circuit's metal and device traces. For the smaller physical proof
and its mutation checks, run

```sh
make rocq-release
```

This verifies the package, stages the exact powered Verilog and
GDS into `build/rocq/release/tt_submission`, regenerates both HDL
outputs from Kôika, and regenerates the logic, device and layout proof
certificates. It checks the assumption inventories, runs mutation tests
and calls `coqchk` on [SiliconAdd.round_trip](../../../formal/theories/SiliconAdd.v)
with its dependencies. Results appear in `build/rocq/release-replay.log`.
A different input requires a fresh verification. The script refuses
to silently use a modified file at its destination. Keep unrelated
layouts outside this generated directory.

Use `make rocq-metal` to replay the [physical trace proof](../../../formal/layout/waveforms.md)
on the same files. It connects the metal on each placed instance, the
clock tree, transistor switching, all sampled macro pins and the saved
register bits for arbitrary finite input sequences.

The separate command below needs KLayout's Python package. It checks
the archived signoff reports, the GDS and OASIS geometries and distinct
labels, and Magic versus KLayout stream-out including the PDK exception
on layer 81/14. Use `make release-files` to extract all views with
only Python.

```sh
make release-signoff
R=build/rocq/release
make equiv UNPOWERED="$R/layout/nl/tt_um_wasm1_wafer.nl.v"
make timed VIEWS="$R/layout"
make io-timing VIEWS="$R/layout"
```

The reports directory contains measured margins,
the delayed simulation results, the separate Tiny Tapeout precheck, and
the independent [Magic/Netgen comparison](../../../formal/physical/README.md). Local
paths in the files under `reports` are normalized. The abbreviated
STA logs under `layout` keep the paths of the build machine. The GDS, netlists,
SDF, SPEF, LEF, configuration and constraints are unmodified. Use the
[original signoff scripts](../../../docs/verification.md) to rerun these
checks. The release target never edits a flow run or uploads the design.

## Scope and interpretation

The core executes a real 39-byte module and returns 42 in this theorem.
The same statement includes digital equivalence for **any** input trace
following reset, and [hierarchical LVS](../../../formal/layout/README.md) with
[device contracts](../../../formal/devices/README.md) on the actual reused cell
geometry. The Wasm execution clause concerns this single program.
For a proof from arbitrary input bytes on these same artifacts, use
`make rocq-tree` and see [the evaluator and its external service](../../../formal/compiler/README.md).
Its [top-level theorem](../../../formal/theories/WAFERProof.v) includes a finite private
bank, two host profiles and an external firewall.
The correspondence between layout layers and devices, the digital
switch and settling model, and the timing and electrical assumptions
are explicit limits. There is no analog waveform or fabrication proof.
The gate argument reasons about the final structural Verilog under the
cell contracts, independently of the HDL writer and the logic synthesis
flow. The GDS parser accepts a restricted grammar. File transport,
identification of the evaluated bytes with the archive, the model
definitions, kernel and [reviewed assumptions](../../../formal/release/assumptions.txt)
remain subject to review.

The release script is outside the kernel. SHA-256 detects accidental
changes against this manifest. Authenticity requires a trusted copy
of the repository. The kernel replays the evidence even when the
file checks succeed.
