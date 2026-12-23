# End-to-end proof for WAFER on IHP 27a

[`IhpRelease.wafer`](port/theories/IhpRelease.v) checks the routed **4×2
SG13CMOS5L macro** used by this target. It instantiates
[`WAFERRelease.wafer`](../../../formal/theories/WAFERRelease.v) with the
IHP gates, transistors and layout. The theorem uses one floorplan for the
WebAssembly contract, the board pin trace and the concrete applications.
The [SKY130 proof](../../../formal/release/README.md) has its own inputs
and build directory.

## Check the release record

Run these commands from the repository root with Git, GNU Make and Python
3.11 or later. The first checks the record. The second also tests that
changes to the evidence are detected.

```sh
make -C targets/ihp27a/rocq verify
make -C targets/ihp27a/rocq test
```

The [index](evidence.json) describes the [recorded run](evidence.tar.xz).
The archive contains the input hashes, byte checks, gate comparison,
build output, assumption reports and recursive kernel log. The recorded
run checks 844 input hashes, 68 required declarations, 558 theorem
reports and seven fault checks. It took 18 minutes 25 seconds with 14
parallel build jobs and the pinned opam packages already installed.

The [IHP workflow](../../../.github/workflows/ihp27a.yaml) checks these against
the checkout before packaging. It compares the downloaded submission with
the checked-in files and separately simulates all 172 opcodes.

## Replay the proof

For an independent proof check, install the
[shared opam switch](../../../formal/README.md#replaying-the-pilot) from
[`formal/wafer.export`](../../../formal/wafer.export). Use Coq 8.18.0,
GNU Make 4.3 or newer, a C/C++ toolchain with Clang, GMP, Git, WABT,
Verilator, Icarus Verilog, Python 3.11 or newer and Yosys 0.52
(`fee39a3284c90249e1d9684cf6944ffbbcbb8f90`).

```sh
eval "$(opam env --switch=wafer --set-switch)"
env -u PDK_ROOT make -C targets/ihp27a/rocq replay JOBS=4
```

The command fetches the three required files from the
[pinned IHP PDK](https://github.com/IHP-GmbH/IHP-Open-PDK/tree/e73adb4045731ddec21634146d536380057f6a26/ihp-sg13cmos5l/libs.ref/sg13cmos5l_stdcell)
and checks their SHA-256 digests. To use an installed copy, set
`PDK_ROOT` to the parent of `ihp-sg13cmos5l` and omit `env -u PDK_ROOT`.
The build also fetches the pinned Kôika, WasmCert and CaDiCaL sources.
No place-and-route run, external DEF or SKY130 installation is needed.

Each run creates a fresh directory under `build/ihp27a-*`. To inspect the
sources alone, run `make -C targets/ihp27a/rocq stage`. The
[staging script](replay.py) copies the shared sources, checks each
preimage and result of the [technology patch](technology.patch) and copies
the [IHP-specific files](port/) into the staged `formal/`. This keeps the
same logical module names in two isolated builds. The shared processor,
Wasm semantics, clients and top-level release contract are unchanged.

The replay invokes the staged `wafer-audit`, including
`coqchk -bytecode-compiler yes` on `WAFER.IhpRelease`, `WAFER.WAFERRelease`
and the fault suites, with their transitive dependencies. Inspect
`build/rocq/wafer-replay.log` and `record/` in the printed tree.
[The record checker](evidence.py) also reads back the packed words supplied
to Rocq, verifies byte extents and digests, and checks each set of
`Print Assumptions` reports against the existing reviewed lists. The
release check in CI establishes provenance. A fresh replay checks proof
terms.

## What connects the implementation to WebAssembly

1. **Gate behavior.** Kôika regenerates [the shared RTL](../../../src/wafer.v).
   The proof checks a comparison against the Kôika reference over the
   outputs and next-state bits for arbitrary matching inputs and state.
   The same structural description spells both [the submitted
   Verilog](../gl/tt_um_wasm1_wafer.v) and the exact powered listing.
   [Supply reconstruction](port/gates/power.py) restores the connections
   omitted by the Tiny Tapeout wrapper. The file hash is pinned to the
   powered listing from the repaired route.
2. **Cell identity and transistors.** The router changes element order and
   polygon traversal. [`IhpLibrary.masters`](port/theories/IhpLibrary.v)
   compares all 39 routed cell types with the original standard-cell GDS
   as permutations of filled rectangles and labels. It also checks the
   [seven generated via types](port/theories/IhpVias.v). The device proof
   uses the actual leaf bodies from the submitted GDS. It matches 327
   devices across those cell types to the pinned SPICE deck, including
   MOS polarity, body, dimensions, parallel fingers and antenna diodes.
   The extracted networks must satisfy the digital cell contracts.
3. **Wiring.** The [routed GDS](../gds/tt_um_wasm1_wafer.gds) has unnamed
   cell references. The [name proposals](port/layout/placements.txt.gz)
   pair them with the powered netlist in GDS reference order. Rocq checks
   coverage, uniqueness, master identity, transforms and the connections
   of all 28,768 placed cells. The connectivity check includes 1,062,994
   shapes, 43 signal terminals and 34 supply stripes. For every contact
   relation between the lower and upper bounds, two named conductors are
   connected exactly when their component identifiers agree.
4. **Clock and reset.** The SG13CMOS5L flip-flop has a separate active-low
   clear. [`IhpRouting.registers`](port/theories/IhpRouting.v) counts
   619 flip-flops and shows that their clear terminals use distinct
   components, each with a path to a placed tie-high output.
   [`IhpReset`](port/theories/IhpReset.v) and `ClockPhases.sample` derive
   the high level from the switch model in both phases. The external
   `rst_n` still resets WAFER through the processor logic.
5. **Execution.** The [shared contract](../../../formal/release/theorem.md)
   relates the physical traces to the boot evaluator, guard, storage
   protocol, standalone and linked guests, and host interactions. It
   includes results, traps, partial conversations and concrete examples
   such as addition returning 42. The deployment bounds, legal host and
   storage behavior, and fair-service premises for progress still apply.

## What to review

The interpretation of Verilog, the GDS layer map, the switch abstraction
and the binding of the delivered files to the proof literals matter.
The IHP model uses Activ 1, GatPoly 5, Cont 6, pSD 14, NWell 31, antenna
marker 99/31, Metal1–4 on 8, 10, 30 and 50, and Via1–3 on 19, 29 and 49.
Abutting tap and source/drain regions can share a salicided edge as in
the [IHP LVS rules](https://github.com/IHP-GmbH/IHP-Open-PDK/blob/e73adb4045731ddec21634146d536380057f6a26/ihp-sg13cmos5l/libs.tech/klayout/tech/lvs/rule_decks/general_connections.lvs#L52-L56).
The model assumes suitable well bias, valid supply
and signal levels, clean clock pulses and enough time for the clock and
data phases to settle. The [10 MHz timing analysis](../timing.csv),
analog effects, DRC, package, shuttle, physical RAM, FPGA implementation
and manufactured silicon require separate checks.

The kernel checks negative examples for corrupted netlists, gate mappings,
switches and connectivity. The [physical fault tests](port/layout/faults.py)
also use copies of the real route to check rejection of a narrowed NAND
diffusion, a changed via template, swapped input labels, swapped placement
names, a missing via and a Metal4 bridge. The diffusion change is tested
both against the original master bytes and by rematching the devices.

A changed layout or cell library needs a new proof run. To regenerate the
placement proposals for a reviewed route, use the matching OpenROAD DEF.

```sh
cd targets/ihp27a
python3 rocq/port/layout/route.py propose gds/tt_um_wasm1_wafer.gds \
    rocq/port/layout/placements.txt.gz /path/to/tt_um_wasm1_wafer.def
```

Review the templates, routing-specific tests and pinned files, then replay
and copy the two files from the new `record/` after review. Keep the
SKY130 release archive separate.
