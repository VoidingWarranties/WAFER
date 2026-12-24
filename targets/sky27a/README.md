# WAFER on Tiny Tapeout SKY 27a

This 3×4 SKY130A macro runs at 10 MHz. See the [3D viewer](https://jordanhorwich.com/WAFER/sky27a/)
and the [Verilog source](../../src/wafer.v). The [pinout and project metadata](info.yaml),
[LibreLane configuration](src/config.json) and [timing constraints](src/)
belong to this target.

## Package the proven layout

The [SKY 27a workflow](../../.github/workflows/sky27a.yaml) uses Tiny Tapeout’s
[custom GDS action](https://github.com/TinyTapeout/tt-gds-action/tree/ttsky27a/custom_gds)
on ordinary pushes to `main` and pull requests. It reads the [GDS](gds/tt_um_wasm1_wafer.gds),
[LEF](lef/tt_um_wasm1_wafer.lef) and [powered gate netlist](gl/tt_um_wasm1_wafer.v)
directly from this target. The [route archive](rocq/route.zip) holds the
three SPEFs, OASIS, other physical views and signoff reports. The
[manifest](rocq/route.json) pins every file and the original design inputs.

Run these commands from the repository root to verify the release and
stage the complete submission under `build/`.

```sh
make release-evidence release-files
python3 targets/sky27a/verify/signoff.py build/rocq/release/layout
ls build/rocq/release/tt_submission
```

The `gds` and `docs` jobs run in parallel. Each stages this target’s
`info.yaml` at the root of its checkout. The `docs` job publishes the
datasheet as the `PDF` artifact in the same SKY 27a run.

The `gds` job checks the proof record and saved timing reports before packaging.
The downloaded submission must carry the current commit and SKY130A process.
The six copied files must match the release byte for byte. Tiny Tapeout
converts GDS to OASIS again, so KLayout compares the mask geometry, outline
and label positions. The formal proof covers the exact GDS.

Independent jobs run Tiny Tapeout precheck and simulate the downloaded netlist.
The gate test uses the PDK revision recorded in the route manifest because
`custom_gds` supplies only the PDK name. It runs the cocotb tests and replays
31,233 clocks covering all 172 opcodes. The [layout index](https://jordanhorwich.com/WAFER/)
uses the checked submission and its render. Only a successful push to
the default branch can publish it.

## Rebuild from RTL

In **Actions → SKY 27a → Run workflow**, select **Rebuild from RTL** to run
the full LibreLane flow. This opt-in run stages the three files in
[`src/`](src/) beside the shared RTL, routes the design and compares all
seven layout files with the archive, ignoring only GDS and SPEF dates.
It leaves the archive and Pages site untouched. For local hardening see
[the physical flow instructions](../../docs/verification.md#physical-flow).

A change to the RTL, project metadata or constraints stops automatic
packaging. Review a new route, repeat signoff and [regenerate the evidence](rocq/evidence.md#preparing-a-new-record)
before replacing the release. A matching rebuild alone does not update it.

- [SKY130 timing, routing and electrical limits](../../docs/implementation.md)
- [End-to-end proof and replay commands](rocq/)
- [Shared release contract](../../formal/release/theorem.md)
