#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
# Run in a fresh working directory with Magic and Netgen from the selected toolchain.
set -eu
scripts=$(cd "$(dirname "$0")" && pwd)
: "${WAFER_VIEWS:?Absolute path containing the submission GDS and powered Verilog}"
: "${PDK_ROOT:?Absolute PDK root}"
export ROUTE_TOP="${ROUTE_TOP:-tt_um_wasm1_wafer}"
top=$ROUTE_TOP
test -r "$WAFER_VIEWS/$top.gds" && test -r "$WAFER_VIEWS/$top.v"
if [ -e stream.spice ] || [ -e stream.rpt ]; then
    echo "Use an empty output directory for each extraction." >&2
    exit 1
fi
sha256sum "$WAFER_VIEWS/$top.gds" "$WAFER_VIEWS/$top.v" \
    "$PDK_ROOT/sky130A/libs.ref/sky130_fd_sc_hd/spice/sky130_fd_sc_hd.spice" \
    "$PDK_ROOT/sky130A/libs.tech/netgen/sky130A_setup.tcl" \
    "$PDK_ROOT/sky130A/libs.tech/magic/sky130A.tech" > inputs.sha256
MAGTYPE=disabled magic -dnull -noconsole -rcfile "$PDK_ROOT/sky130A/libs.tech/magic/sky130A.magicrc" \
    "$scripts/extract.tcl" > magic.log 2>&1
grep -qx WAFER_EXTRACTION_COMPLETE magic.log
test -s stream.spice
netgen -batch source "$scripts/compare.tcl" > netgen.log 2>&1
sha256sum -c inputs.sha256
tail -n 14 netgen.log
grep -q 'Circuits match uniquely' netgen.log
python3 "$scripts/check.py"
grep -E "warnings?$" magic.log || true
