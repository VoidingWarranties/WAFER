# Stream-based reference check

From the project root, with Magic, Netgen, Python and the selected
open_pdks tree available, use an empty output directory.

```sh
make release-files
export WAFER_VIEWS="$PWD/build/rocq/release/tt_submission"
mkdir -p build/gds-lvs
(cd build/gds-lvs && ROUTE_TOP=tt_um_wasm1_sable ../../formal/physical/extract.sh)
```

The archived route still uses its original top cell name. Omit
`ROUTE_TOP` for a new WAFER route.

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
device primitives. Its seven disconnected top pins are the unused
inputs `ena` and `uio_in[7:2]`.

Magic reported two missing terminals in `decap_3`. It connected the
remaining terminals to VGND and VPWR, respectively. In `diode_2` it
could not determine a device boundary. Review `feedback.txt` before
using the extracted devices for other analyses. The
[Rocq geometry proof](../layout/README.md) and
[device checks](../devices/README.md) read the GDS independently.
