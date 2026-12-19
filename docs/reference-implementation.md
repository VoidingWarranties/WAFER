# Reference implementation before the Kôika rewrite

These measurements and the render below belong to the hand-written core.
See [the current route](implementation.md) for the checked release.

**tt_um_wasm1_sable** • sky130A • 3×4 tiles • 508.76 × 511.36 µm • 10 MHz

![Routed Sable macro, rendered from the final GDS](layout.png)

The layout passed all 19 applicable Tiny Tapeout prechecks locally.
Magic reported zero DRC errors. Netgen matched the extracted and schematic
circuits. OpenROAD ended with zero routing and antenna violations. Worst
setup slack was +65.7200 ns and worst hold slack was
+0.0566 ns at a 100 ns period. These results apply to
the macro. Shuttle integration and physical testing are still required.

## Electrical review

**All nine signoff corners met the transition, capacitance and fanout
limits.** A separate OpenSTA run measured the following values on the
exported netlist and extracted wiring.

| Constraint | Pin | Corner | Measured | Limit |
|---|---|---|---:|---:|
| Transition | `wire3415/A` | `max_ss_100C_1v60` | 0.5662 ns | 0.7500 ns |
| Capacitance | `_15736_/Y` | `max_ss_100C_1v60` | 4.676 fF | 20.152 fF |
| Fanout | `clkbuf_2_0_0_clk/X` | `nom_tt_025C_1v80` | 9 | 10 |

The capacitance entry is the smallest remaining margin relative to
the applicable limit. A different pin can have a larger load.

During placement, [pnr.sdc](../src/pnr.sdc) limits fanout to 8.
This leaves room for antenna diodes added later. At signoff,
[signoff.sdc](../src/signoff.sdc) loads the standard constraints,
including a fanout limit of 10. The table uses that final limit.
The exported SDC still contains the placement target, so the independent
CSV reports a margin of −1 for fanout 9. The margin against the signoff
limit is +1. All nine `checks.rpt` files report zero fanout violations.

For early sizing, the design uses a conservative wiring model in
[config.json](../src/config.json). On a preliminary layout the maximum
RC extraction gave about 0.21 fF/µm median total capacitance per unit
length on signal nets from 10 to 100 µm. The planning values are 0.23,
0.23, 0.27 and 0.24 fF/µm for met1 through met4. Signoff reads the
extracted minimum, nominal and maximum SPEFs for the final wiring.

Clock and data repeaters break up long routes. Synthesis and resizing
exclude a set of small buffers and delay cells that produced slow
edges in earlier trials.

The table gives slack in nanoseconds. The last three columns count
violating pins in each report. A net can appear at many pins and a pin
can appear at several corners. The limits are 0.75 ns transition,
0.2 pF or the stricter library limit, and fanout 10.

| Wire model and cell corner | Setup | Hold | Slew | Load | Fanout |
|---|---:|---:|---:|---:|---:|
| `nom_tt_025C_1v80` | +75.6974 | +0.2382 | 0 | 0 | 0 |
| `nom_ss_100C_1v60` | +66.2159 | +0.7029 | 0 | 0 | 0 |
| `nom_ff_n40C_1v95` | +77.0927 | +0.0580 | 0 | 0 | 0 |
| `min_tt_025C_1v80` | +75.8094 | +0.2347 | 0 | 0 | 0 |
| `min_ss_100C_1v60` | +66.6905 | +0.6970 | 0 | 0 | 0 |
| `min_ff_n40C_1v95` | +77.1683 | +0.0566 | 0 | 0 | 0 |
| `max_tt_025C_1v80` | +75.5792 | +0.2434 | 0 | 0 | 0 |
| `max_ss_100C_1v60` | +65.7200 | +0.7117 | 0 | 0 | 0 |
| `max_ff_n40C_1v95` | +77.0099 | +0.0596 | 0 | 0 | 0 |

The three RC extractions are crossed with typical (25 °C, 1.80 V),
slow (100 °C, 1.60 V) and fast (−40 °C, 1.95 V) libraries. OpenSTA
reported 9.5109 ns maximum input setup and 1.6159 ns maximum
input hold. Clock-to-output arrival ranged from 1.1505 to 7.8842 ns.
Allow for the shuttle mux, pads, clock skew, board and external controller
in addition to these macro numbers. See [the interface timing
method](verification.md#external-interface-timing).

## Area, routing and power

| Metric | Result |
|---|---:|
| Mapped logic cells before placement | 9,633 |
| Mapped cell area before placement | 96,349.91 µm² |
| Rising-edge flip-flops | 641 |
| Cells excluding fill and taps, Tiny Tapeout report | 13,985 |
| Instances including taps and fill | 51,326 |
| Signal routing length | 754.614 mm |
| Highest signal metal | met4 |

At nominal conditions, OpenSTA estimated 0.758 mW average
power using [the gate replay](verification.md#replay-power-estimate)
with activity recorded on all 48,527 modeled pins. This is a functional
simulation estimate over 3.1233 ms at 10 MHz and excludes external
storage. It is workload-dependent. Default activity gave 3.89 mW.
The default-activity power-grid analysis reported 54.7 µV maximum VPWR drop
and 62.4 µV maximum VGND rise. Workload activity and the real supply
network can change those values. Seven unused inputs are intentional
(`ena` and `uio_in[7:2]`). Zero critical pins were disconnected.

## Checks on the routed implementation

- Yosys and ABC proved all 24 output bits and 641 next-state bits
  equivalent to the generically synthesized logic under the documented
  state mapping.
- The [full WG 1.0 suite](verification.md#full-suite-on-the-routed-logic)
  passed on the post-route cell functions and loader. Each of the
  741,217,063 rising edges produced the same 24 output bits as the RTL.
- The powered Sky130 netlist passed the cocotb pin test. It matched
  every clock of the 31,233-clock all-opcode trace. Simulated with the
  synthesized iCE40 external store, it produced 3,628,800 for 10!.
- Both models returned 42 with the value or control stack exactly
  full. Asking for one more slot trapped with status 9. All 42,807,742
  clocks of the [boundary tests](verification.md#exact-stack-bounds)
  matched between the routed logic and RTL.
- [Routed delay simulations](verification.md#pin-replay-with-routed-delays)
  matched the pin trace at all nine corners. The first clock rise and
  fall and the first Q event at every register agreed with the expected
  propagation times at 1 ps resolution. The rising clock arrival spanned
  713 to 2392 ps across the nine corners.
  Setup and hold were checked separately with static timing analysis.
- The [Magic and KLayout GDS files](verification.md#comparing-the-two-layout-exporters)
  matched in device and wiring geometry. The only polygon difference
  was the 32.1456 µm² `areaid.lowTapDensity` marker on 81/14 generated
  by Magic, the single layer excluded in the PDK comparison settings.
  Both exports placed all 45 pin names correctly and covered all 69 LEF
  pin rectangles. KLayout omitted 24 repeated supply labels.
- KLayout found equal polygon coverage across all 35 layers in the
  exported GDS and OASIS. Every distinct label string and position
  matched. OASIS coalesced 2,588 duplicate labels at identical positions.
  The LEF boundary agreed with both streams.

## Build provenance

- Hardening revision `eaa995690e2741cab05546dac539f1fccbf6beab`
- Tiny Tapeout support tools `a329b99ef7e38e8c7953c06e2a02fb94bf67dbdd`
- LibreLane 3.0.17, open_pdks `8afc8346a57fe1ab7934ba5a6056ea8b43078e71`
- Precheck open_pdks `0536d02d875c8f67dd7cca3902ac457e62f20005`

The local build used the checked-in design and the template-generated
configuration. LibreLane ran in stages, using its saved output state
to resume at each stage.

A separate clean checkout of the hardening revision also completed
the full flow in one invocation with two jobs. Its routing inputs
matched byte for byte. The final GDS, DEF, LEF, SDC, two netlists,
three SPEFs and nine SDFs [matched](verification.md#comparing-two-builds)
after excluding creation timestamps. Both runs passed the checks
in `make signoff`.

The published source includes subsequent documentation and verification
changes. The design sources and `info.yaml` match the hardening revision.
See [reproduction steps](verification.md#physical-flow).

## Before ordering

Choose an available shuttle position that accepts a 3×4 macro. A
four-row block needs a suitable location across the multiplexer rows.
Set the author and optional Discord account in `info.yaml`, check the
module name, review the electrical results, then run the target
shuttle's current workflows on the exact revision to be submitted.
The local layout archive has no GitHub URL or workflow run ID.
