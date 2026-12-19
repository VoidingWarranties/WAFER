# Hierarchical connectivity and device extraction

These are proof targets for a SKY130 HD macro on the 3 × 4 template. Use
the [pinned switch](../README.md), the [gate proof prerequisites](../gates/README.md)
and the matching PDK. The build needs both the submitted GDS and its
powered structural Verilog. Run from the repository root.

```sh
make rocq-cells
make rocq-layout GDS="$gds" PNL="$pnl"
make rocq-silicon GDS="$gds" PNL="$pnl"
```

The last target includes the powered macro, device, cell and layout checks,
the physical fault tests and a joint independent proof replay. Run the
[conventional GDS extraction](../physical/README.md) separately. A changed
route requires new evidence. Check the file digests under
`build/rocq/{geometry,equiv}` against the files going to fabrication.

## What is proved

* `GdsStream.masters` checks the stream grammar, units, unique cell names
  and each reused cell's exact structure name and element bytes. Timestamps
  do not determine cell identity. A changed cell or an unsupported element
  causes rejection. `GdsElement.parse_complete` gives a sequential parse
  covering the entire body. The accepted subset permits orthogonal polygons,
  restricted library paths, text and single references with reflections and
  rotations used by the placer. Instance names come from property 61.
* `Manhattan.pixels` and `Clip` use a 1 nm grid. Their specifications are
  even-odd filling, union, intersection and difference. `LeafGeometry.cut`
  separates channels from diffusion, and resistor regions from ordinary
  polysilicon. The checker verifies well and implant membership, via landings,
  body labels, rail coverage, and contacts to each labelled terminal.
* `DevicesFromMask` probes the channel gate area and both full faces,
  checks the diode marker and identifies resistor endpoints. It compares
  the complete multiset of parts against the SPICE deck up to exchanging
  source and drain. `CellLibrary.technology` includes the
  [digital behavior proofs](../devices/README.md) on the extracted parts.
  Shared masks can have multiple uses, including an unloaded output or
  either side of a constant generator.
* `Sites` checks the legal grid, alternating orientation, complete coverage,
  no overlapped sites and a pair of bulk taps in every row. All lower cell
  layers are inset. The local interconnect, its vias and metal 1 are
  explicitly transformed, including shapes extending beyond row boundaries.
  `Hierarchy.component` relates each instance to the checked leaf model.
  Local component identifiers encode the instance and local node. Within
  a leaf, a shortcut between terminal shapes represents a proved conducting
  path. Unconnected local nodes have separate labels above the schematic
  identifier range. `Pads` checks the die interface against all 43 signal
  locations, 26 supply rectangles and their names. Each pad must be covered
  by drawing metal before it is used to anchor a connection.
* `LayoutInstance.hierarchical_lvs` binds the embedded GDS to the powered
  description. For every contact interpretation within the bounds below,
  every modeled conductor has a path to a labelled component. Two labelled
  conductors have a path between them **if and only if** their schematic
  identifiers agree. `Silicon.macro` shares that description with the
  cycle theorem from the [gate proof](../gates/README.md).

## Contact bounds and evidence

The lower bound connects coplanar rectangles sharing an edge or area and
contacts overlapping a conductor by positive area. The upper bound includes
corners, via-to-via contacts and every touching pair whose layer intervals
intersect. A leaf's proved local connections are in both bounds.
`Connectivity.sound` uses a rank-decreasing spanning forest to establish
paths, then proves that no possible contact crosses a component label.
`Contact.complete` proves completeness of the recursive spatial partition,
including shapes crossing a split plane.

The OCaml searches use extracted versions of the geometry functions.
Python proposes leaf maps and C++ proposes a forest using a different
spatial index. Rocq recomputes geometry, mappings, graph checks and all
contact bounds on the embedded bytes. A buggy search can prevent a proof.
The hints alone never certify connectivity. As for the gate proof, the
file-to-literal correspondence needs an independent digest and packing
check. The proof objects contain ordinary primitive arrays and replay
without the data-loading plugin.

`layout-negative` runs the search from scratch on four copies of the actual
GDS. It changes a NAND diffusion vertex, swaps two input labels, deletes a
signal via and adds a metal-4 bridge. Each must fail at its intended stage.
`LayoutFaults` also has a small positive test and proves that no alternative
certificate could mask its deleted via or extra bridge.

## Behaviour at the pins

The [waveform proof](waveforms.md) uses the component labels established
by this checker to propagate the digital switch model to every macro
terminal, including reset and the routed clock distribution.

## Physical assumptions

Layer meanings are part of the model. In leaf cells, 64/20 is n-well,
65/20 and 65/44 are active and tap, 66/20, 66/15 and 66/44 are poly,
resistive poly and local contacts. Layers 67 and 68 hold local interconnect
and metal 1, with 67/44 cuts. The checker uses 78/44, 93/44, 94/20 and
95/20 as process selectors, 81/4 as a site boundary and 81/23 as the
protection marker. Pin and boundary annotations 64/16, 67/16, 68/16,
122/16 and 236/0 and 83/44 text do not create conductors. Top routing
uses 67–71/20, cuts 67–70/44 and 71/16 pin markers. 235/4 is the die
boundary and 81/14 is a low-tap-density annotation.

The abstraction assumes correct layer interpretation, continuous
appropriately biased wells on legal abutments and an insulating substrate
between distinct signal conductors. The switch model applies under its
stated settling, power and loading conditions. LVS establishes connectivity
within this model. Timing, parasitics, DRC, antenna, IR drop, manufacturing
defects, package and shuttle integration require separate evidence.
