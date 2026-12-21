# SPDX-License-Identifier: Apache-2.0
# Estimate typical core-only average power on the replay workload.
set top tt_um_wasm1_wafer
set final runs/wokwi/final
set libdir $::env(PDK_ROOT)/sky130A/libs.ref/sky130_fd_sc_hd/lib
read_liberty $libdir/sky130_fd_sc_hd__tt_025C_1v80.lib
read_verilog $final/nl/$top.nl.v
link_design $top
read_sdc $final/sdc/$top.sdc
read_spef $final/spef/nom/$top.nom.spef
puts "Power with default activity"
report_power -digits 6
read_vcd -scope replay/dut build/activity.vcd
report_activity_annotation
puts "Power with replay activity"
report_power -digits 6
