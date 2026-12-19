# Stream-based reference check

From the project root, with Magic, Netgen, Python and the selected
open_pdks tree available, use an empty output directory.

```sh
make release-files
export SABLE_VIEWS="$PWD/build/rocq/release/tt_submission"
mkdir -p build/gds-lvs
(cd build/gds-lvs && ../../formal/physical/extract.sh)
```

Magic reads the GDS without importing the DEF or abstract cell views. It
uses library SPICE for port order. Netgen compares this extraction with
the powered structural Verilog and the library SPICE using the SKY130A
setup. The script rechecks the input hashes and examines the hierarchical
comparison and pin sets. Keep the logs, JSON, feedback and extracted
SPICE, including warnings.

## Kôika route

The [release package](../release/README.md) contains the results under
`reports/netgen` and `reports/signoff/final-gds`. Magic 8.3.715 and
Netgen 1.5.337 matched the candidate with 13,976 top nets and 45 top
pins. Netgen compared 116 named cell pairs below the top with five
device primitives. Magic reported two warnings for `decap_3` and one
for `diode_2`. The checker records these warnings. Review them before
using this extraction independently. The [Rocq geometry proof](../layout/README.md)
and [device checks](../devices/README.md) read the GDS independently.

## Hand-written reference run

The saved GDS had SHA-256
`1f9c8b67e07502c6dba40aa844c28c2268360a8d0d1fa953ef9818bb9bb2ad9d`
and the powered netlist had
`a25e2981354a6b001bd9cf155ddb55145fac8b54a045e9dbe4a421cd9203c63c`.
Magic 8.3.715 (2d29aa6a) and Netgen 1.5.337 (91972c78) reported a unique
match with 13,722 top nets and 45 top pins, including seven unused pins.
There were 109 named cell comparisons below the top and five device
primitives treated as black boxes. The setup merges or ignores some
physical-only structures. These counts do not establish full cell coverage.

Magic reported two missing-terminal warnings in `decap_3` with the
remainders connected to the rails and one unresolved device boundary
in `diode_2`. Review these before relying on the extracted devices.
This conventional check relies on the extraction tools, device definitions
and comparison rules. The Rocq connectivity and switch proofs have separate
acceptance criteria in [the plan](../../docs/plan.md).
