# SPDX-License-Identifier: Apache-2.0
set name tt_um_wasm1_sable
set root $::env(PDK_ROOT)/sky130A
set layout [readnet spice stream.spice]
set design [readnet spice $root/libs.ref/sky130_fd_sc_hd/spice/sky130_fd_sc_hd.spice]
readnet verilog $::env(SABLE_VIEWS)/$name.v $design
lvs "$layout $name" "$design $name" $root/libs.tech/netgen/sky130A_setup.tcl stream.rpt -json
quit
