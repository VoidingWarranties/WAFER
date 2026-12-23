# SKY 27a physical implementation

These results describe the [SKY130A target](../targets/sky27a/).
See [IHP 27a](../targets/ihp27a/#timing-and-routing) for the separate
4×2 layout and its three timing corners.

The Kôika design fits the original **3 × 4 Tiny Tapeout tiles**. The
macro is 508.76 × 511.36 µm on SKY130A. Its area is 0.26016 mm². It
uses a single 10 MHz clock. All 19 applicable Tiny Tapeout prechecks
passed locally. The proof covers the exact [candidate GDS](../targets/sky27a/gds/tt_um_wasm1_wafer.gds)
and [powered netlist](../targets/sky27a/gl/tt_um_wasm1_wafer.v).

![Actual metal routing and vias of the Kôika processor](wiring.png)

KLayout rendered the [pinned GDS](../targets/sky27a/rocq/route.json).
Dark blue shows local interconnect and metal 1, teal shows metal 2,
orange shows metal 3, and pale gold shows metal 4. White marks the pin
rectangles. The 13 pairs of long vertical rails feed the rows of cells.
The 43 small signal pins run along the top edge. These are on-die
connections to the Tiny Tapeout harness. The package is shared.

To reproduce the figure, use KLayout 0.29.12's Python package.

```sh
make release-files
python3 targets/sky27a/rocq/plot.py
```

The renderer checks the input digest and writes `build/wiring.png`.
The [original floorplan and measurements](https://github.com/VoidingWarranties/WAFER/blob/5651a31679f816ec8b1ce410a7d3b9c7f44621e3/docs/implementation.md)
are available in Git history for comparison.

### Template and shuttle space

The [Sky130 template workflow](https://github.com/TinyTapeout/ttsky-verilog-template/blob/main/.github/workflows/gds.yaml)
uses `ttsky27a`, as does this repository. The example `info.yaml` comment
lists only some of the valid sizes. The [project validator](https://github.com/TinyTapeout/tt-support-tools/blob/main/project_info.py)
checks the [technology size table](https://github.com/TinyTapeout/tt-support-tools/blob/main/tech/sky130A/tile_sizes.yaml),
which includes `3x4` with exactly this outline. These links were checked
on 19 December 2026. See the [pinned tools revision](../targets/sky27a/rocq/route.json)
for the local build. The flow can use this template. Space on a particular
shuttle still needs confirmation before ordering. Changing the outline
requires another layout, signoff and verification run.

## Electrical review

Worst setup slack is **+68.6625 ns**. Worst hold slack is **+0.0730 ns**.
The nine OpenSTA corners combine minimum, nominal and maximum interconnect
parasitics with fast, typical and slow cell libraries. Each report has zero
transition, capacitance and fanout violations at the signoff limits.

| Wire model and cell corner | Setup (ns) | Hold (ns) |
|---|---:|---:|
| `min_ff_n40C_1v95` | +76.5029 | +0.0730 |
| `min_tt_025C_1v80` | +74.7224 | +0.2769 |
| `min_ss_100C_1v60` | +69.5676 | +0.7773 |
| `nom_ff_n40C_1v95` | +76.3968 | +0.0747 |
| `nom_tt_025C_1v80` | +74.5643 | +0.2793 |
| `nom_ss_100C_1v60` | +69.1313 | +0.7876 |
| `max_ff_n40C_1v95` | +76.2946 | +0.0767 |
| `max_tt_025C_1v80` | +74.4184 | +0.2822 |
| `max_ss_100C_1v60` | +68.6625 | +0.8003 |

| Tightest constraint | Pin | Corner | Measured | Signoff limit |
|---|---|---|---:|---:|
| Transition | `fanout3197/A` | `max_ss_100C_1v60` | 0.687732 ns | 0.750000 ns |
| Capacitance | `_12393_/Y` | `max_ss_100C_1v60` | 4.019 fF | 15.574 fF |
| Fanout | `max_cap3720/X` | `nom_tt_025C_1v80` | 10 | 10 |

The capacitance row gives the smallest margin to a pin's own limit.
The [placement target](../targets/sky27a/src/pnr.sdc) of eight loads leaves some
room for diodes. The independent electrical CSV uses that target and
reports −2. The [signoff constraints](../targets/sky27a/src/signoff.sdc) allow ten,
leaving **zero spare loads** on the busiest net. Recheck any changes
to the load or the design.

The worst macro input requirements were 9.691879 ns setup and 1.905136 ns
hold, both on `uio_in[1]`. Output arrivals ranged from 1.232311 ns on
`uo_out[0]` to 10.380602 ns on `uio_out[2]`. Budget for the mux, pads,
clock skew, board and store separately. Slowing the clock cannot repair
a hold violation. See the [measurement method](verification.md#external-interface-timing).

## Area, routing and power

| Metric | Reference Verilog | Kôika release |
|---|---:|---:|
| Mapped cells before placement | 9,633 | 9,586 |
| Mapped area (µm²) | 96,349.91 | 95,128.736 |
| Mapped rising-edge flip-flops | 641 | 619 |
| Placed instances excluding taps and fill | 13,985 | 14,227 |
| All placed instances | 51,326 | 50,713 |
| Routed wire length (mm) | 754.614 | 783.097 |
| Highest signal metal | met4 | met4 |
| Worst hold (ns) | +0.0566 | +0.0730 |

The source has 623 state bits. Three LEB return bits duplicate others
and one is constant under the proved reset invariant. This accounts for
the 619 flip-flops in the final netlist. Synthesis area fell by 1.27%
while the routes grew by 3.77%. No smaller outline has been qualified.

At nominal conditions OpenSTA estimated 0.7563322 mW for the
[board replay](verification.md#replay-power-estimate), using 48,756
pin activities over 3.1233 ms. Default activity in the same OpenSTA
run gave 5.754 mW. The flow's static grid analysis reported 41.52 µV
maximum VPWR drop and 47.39 µV maximum VGND rise. Power is workload
dependent and excludes the external store. Seven unused inputs
(`ena` and `uio_in[7:2]`) are intentional. No critical pins were
disconnected.

## Checks on the routed implementation

* [Digital equivalence](../formal/theories/Routed.v) covers every input
  trace after reset. SMTCoq checks the comparison of Kôika's circuit
  with the powered structural netlist. A separate ABC comparison also
  passed.
* The [hierarchical checker](../formal/layout/README.md) reads the GDS
  and accounts for 50,713 placed instances of 119 masters. It checks
  1,989,487 rectangles and a partition into 38,842 components. The
  [cell proofs](../formal/devices/README.md) use a digital switch model.
* OpenROAD reported zero routing and antenna violations. Magic DRC and
  Netgen LVS passed. An independent [stream extraction](../formal/physical/README.md)
  matched the powered netlist with 45 top pins. Read the three device
  warnings before using this extraction for other analysis.
* Magic and KLayout agreed on all 69 LEF pin rectangles. Polygon XOR
  found only the 32.1456 µm² `areaid.lowTapDensity` marker on layer
  81/14, the documented exception. KLayout omitted 24 repeated supply
  labels. GDS and OASIS agreed on all 35 layers and distinct labels.
  OASIS coalesced 2,969 duplicate text copies.
* The [WG gate replay](verification.md#full-suite-on-the-routed-logic)
  matched all 24 output bits against the RTL on 741,217,063 clocks.
  With SDF delays, the 31,233-clock all-opcode board trace passed at
  all nine corners. The first register clock and data events matched
  the extracted paths at 1 ps resolution. Rising-edge arrivals ranged
  from 752 to 2,669 ps. Static timing analysis checks setup and hold.

## Build provenance

The [release manifest](../targets/sky27a/rocq/route.json) pins source
revision `68e930de04c93624e316b0b3c0ccf7c4b154b8ce`, Tiny Tapeout tools
`a329b99ef7e38e8c7953c06e2a02fb94bf67dbdd`, LibreLane 3.0.17 and open_pdks
`8afc8346a57fe1ab7934ba5a6056ea8b43078e71`. The precheck used open_pdks
`0536d02d875c8f67dd7cca3902ac457e62f20005`. All measurements refer to
the archived candidate. Use [these build instructions](../targets/sky27a/rocq/README.md)
for the exact inputs. A fresh physical run needs its own proofs.

## Before ordering

The design has no reserved shuttle slot or silicon measurements. Check
availability for four adjacent rows, the shuttle template and the module
name. Confirm the author and optional handle in [the SKY metadata](../targets/sky27a/info.yaml). Run the
target workflows on the exact revision. Review timing under the actual
mux and pad loads, reset sequencing, electrical conditions and the
external controller. Any changed input needs a new binding and replay.
