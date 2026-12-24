# WAFER on Tiny Tapeout IHP 27a

This 4×2 digital macro uses the [shared WAFER RTL](../../src/wafer.v) and
the IHP SG13CMOS5L process. It targets 10 MHz. The [IHP end-to-end proof](rocq/)
connects the WebAssembly contract to this target's exact gate netlist
and routed GDS. The [SKY130 proof](../sky27a/rocq/) uses a separate
layout and release record.

From the repository root, run `make -C targets/ihp27a/rocq verify` to
check the recorded evidence or `env -u PDK_ROOT make -C targets/ihp27a/rocq replay`
with the [proof toolchain](rocq/#replay-the-proof) to recheck the theorems.

## CI and layout files

The [IHP 27a workflow](../../.github/workflows/ihp27a.yaml) uses Tiny Tapeout's
[custom GDS action](https://github.com/TinyTapeout/tt-gds-action/tree/ttihp27a/custom_gds)
to package the final [GDS](gds/tt_um_wasm1_wafer.gds),
[LEF](lef/tt_um_wasm1_wafer.lef) and
[gate netlist](gl/tt_um_wasm1_wafer.v). The netlist omits the supply
ports as required by the IHP wrapper. The layout includes the power pins.

The workflow stages [info.yaml](info.yaml) at the root of the runner's
checkout. It runs the 27a precheck, builds the datasheet and compares the
downloaded submission to the checked-in files. It replays [the board
trace](../../board/wafer.bin) on the downloaded gate netlist with Tiny Tapeout’s
Icarus Verilog 13 and IHP cell models, checking 31,233 clocks and coverage
of all 172 opcodes.

Open the [IHP 27a viewer](https://jordanhorwich.com/WAFER/ihp27a/) or
download the GDS from the [layout index](https://jordanhorwich.com/WAFER/).
The [site build](../../.github/pages/) uses the `tt_submission` and
`gds_render` artifacts from the same checked revision as SKY 27a.
Both targets publish together after their checks pass on the default branch.

From the repository root, check the file identities with
`sha256sum -c targets/ihp27a/SHA256SUMS`. If the RTL changes, rebuild and
recheck the physical implementation before updating the files and hashes.
The custom GDS action packages the stored layout without rerouting it.

## Timing and routing

The [extracted timing results](timing.csv) use a 100 ns period and the
propagated clock tree. The worst setup slack was +73.324 ns at the slow
corner. The worst hold slack was +0.193 ns at the fast corner. All three
corners passed slew, capacitance and fanout limits. These figures are for
the local macro. The hosted precheck does not rerun timing analysis.

Signal routing uses Metal2 through Metal4 with Metal1 pin access. The
original route exceeded the slow-corner transition limit on net `_03231_`.
The [repair](repair-link.sh) adds one `sg13cmos5l_buf_4` near `_11667_`,
reuses the Metal4 trunk and reconnects the buffer before the final
detailed route and fill. The final layout retains 6,495 decoupling cells.

## Reproduce the repair

On Linux with Git, Python 3.12, uv and Docker, run from the repository root

```sh
bash targets/ihp27a/run.sh --from-checkpoint
```

The script checks the shared source, stages an ignored RTL copy for
LibreLane and restores the intermediate OpenROAD database from
`checkpoint.tar.xz`. It verifies the checkpoint, applies the placement-specific
repair and continues the flow. Look in the new
`targets/ihp27a/runs/rerun-*/final/` directory for the repaired outputs.
The checkpoint itself precedes the repair. The script leaves the
checked-in layout files untouched.

Run without `--from-checkpoint` to start from RTL. A fresh placement can
change the net names and geometry. The repair checks the expected driver,
position and routed segment before editing the design. A changed route
requires a fresh review of slew and wiring.

- [Tiny Tapeout support tools](https://github.com/TinyTapeout/tt-support-tools/tree/a329b99ef7e38e8c7953c06e2a02fb94bf67dbdd)
- [IHP Open PDK](https://github.com/IHP-GmbH/IHP-Open-PDK/tree/e73adb4045731ddec21634146d536380057f6a26/ihp-sg13cmos5l)
- [LibreLane settings, image digest and build steps](run.sh)
