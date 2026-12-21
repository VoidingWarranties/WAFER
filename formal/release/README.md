# Replaying the Kôika route

[route.zip](route.zip) contains the physical proof inputs for the WAFER
RTL at `cc85494e248dc4478d75f4ec8ba86394c15b9f0b`. The
[manifest](route.json) records the input files, tool revisions, three
PDK digests, archive and every member. The copy of the macro in
`tt_submission` is a local candidate for a Tiny Tapeout run. It has
neither been submitted nor tested in silicon.

## Archived identifiers

The archived top cell is `tt_um_wasm1_sable`. New synthesis uses
`tt_um_wasm1_wafer`. The archive, route manifest and all extracted
members retain their original names and bytes. The bundle checker
reverses the project rename in memory and checks each design input
against its original digest. The proof build uses the archived name
for its exact Verilog and GDS parsers when reading the pinned netlist.
Fresh routes use the WAFER name.

## Reproduction

For the source inventory and archived build logs, see the
[release record](evidence.md). Run `make release-evidence` to check
the digests, the declaration lists and agreement of the reports.

From a fresh checkout, set `PDK_ROOT` to the parent of the pinned
`sky130A` PDK and follow [the switch instructions](../README.md).
Use Python 3.11 or later. No reroute or access to the original run
directory is required.

For the [combined release theorem](theorem.md), use `make rocq-wafer`.
This includes the evaluated Wasm loader, indexed storage, firewall and
the circuit's metal and device traces. For the smaller physical proof
and its mutation checks, run

```sh
make rocq-release
```

This verifies the package, extracts the exact powered Verilog and
GDS into `build/rocq/release/tt_submission`, regenerates both HDL
outputs from Kôika, and regenerates the logic, device and layout proof
certificates. It checks the assumption inventories, runs mutation tests
and calls `coqchk` on [SiliconAdd.round_trip](../theories/SiliconAdd.v)
with its dependencies. Results appear in `build/rocq/release-replay.log`.
A different input requires a fresh verification. The script refuses
to silently use a modified file at its destination. Keep unrelated
layouts outside this generated directory.

Use `make rocq-metal` to replay the [physical trace proof](../layout/waveforms.md)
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
make equiv UNPOWERED="$R/layout/nl/tt_um_wasm1_sable.nl.v"
make timed ROUTE_TOP=tt_um_wasm1_sable VIEWS="$R/layout"
make io-timing ROUTE_TOP=tt_um_wasm1_sable VIEWS="$R/layout"
```

The reports directory contains abbreviated STA inputs, measured margins,
the delayed simulation results, the separate Tiny Tapeout precheck, and
the independent [Magic/Netgen comparison](../physical/README.md). Local
paths in the archived text reports are normalized. The GDS, netlists,
SDF, SPEF, LEF, configuration and constraints are unmodified. Use the
[original signoff scripts](../../docs/verification.md) to rerun these
checks. The release target never edits a flow run or uploads the design.

## Scope and interpretation

The core executes a real 39-byte module and returns 42 in this theorem.
The same statement includes digital equivalence for **any** input trace
following reset, and [hierarchical LVS](../layout/README.md) with
[device contracts](../devices/README.md) on the actual reused cell
geometry. The Wasm execution clause concerns this single program.
For a proof from arbitrary input bytes on these same artifacts, use
`make rocq-tree` and see [the evaluator and its external service](../compiler/README.md).
Its [top-level theorem](../theories/WAFERProof.v) includes a finite private
bank, two host profiles and an external firewall.
The correspondence between layout layers and devices, the digital
switch and settling model, and the timing and electrical assumptions
are explicit limits. There is no analog waveform or fabrication proof.
The gate argument reasons about the final structural Verilog under the
cell contracts, independently of the HDL writer and the logic synthesis
flow. The GDS parser accepts a restricted grammar. File transport,
identification of the evaluated bytes with the archive, the model
definitions, kernel and [reviewed assumptions](assumptions.txt)
remain subject to review.

The release script is outside the kernel. SHA-256 detects accidental
changes against this manifest. Authenticity requires a trusted copy
of the repository. The kernel replays the evidence even when the
file checks succeed.
