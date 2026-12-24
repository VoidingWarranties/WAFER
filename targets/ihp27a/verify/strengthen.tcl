# SPDX-License-Identifier: Apache-2.0
# WAFER 68e930d on IHP 27a, additional buffer on the post-route NOR4 net.
read_liberty $::env(TYP_LIB)
read_db $::env(BASE_DB)
set b [ord::get_db_block]
set d [$b findInst _11667_]
set n [$b findNet _03231_]
if {$d eq "NULL" || $n eq "NULL"} {error "Missing target on this checkpoint"}
set box [$d getBBox]
if {[[$d getMaster] getName] ne "sg13cmos5l_nor4_1" || [$box xMin] != 749760 || [$box yMin] != 230580 || [llength [$n getITerms]] != 3} {error "Unexpected placement or driver"}
foreach {inst pin} {_11667_ Y _11668_ B _12310_ A} {
    set term [[$b findInst $inst] findITerm $pin]
    if {[[$term getNet] getName] ne "_03231_"} {error "Unexpected connectivity"}
}
set_routing_layers -signal Metal2-Metal4 -clock Metal2-Metal4
set_global_routing_layer_adjustment Metal2 0.44
set_global_routing_layer_adjustment Metal3 0.01
global_route -start_incremental
insert_buffer -buffer_cell sg13cmos5l_buf_4 -net _03231_ -buffer_name drt_slew_repair -net_name drt_slew_branch -location {745.92 230.58}
set buffercells [list]
foreach i [$b getInsts] {
    if {[string match "drt_slew_repair*" [$i getName]]} {lappend buffercells $i}
}
if {[llength $buffercells] != 1} {error "Expected one new buffer"}
set buf [lindex $buffercells 0]
set new [[$d findITerm Y] getNet]
$buf setOrient R0
$buf setLocation 745920 230580
$buf setPlacementStatus PLACED
global_connect
foreach term [$buf getITerms] {puts "BUF [[$term getMTerm] getName] -> [[$term getNet] getName]"}
check_placement -verbose
global_route -end_incremental -allow_congestion -congestion_iterations 42
foreach it [list $n $new] {
    puts "NET [$it getName]: guides [llength [$it getGuides]], wire [$it getWire], terms [llength [$it getITerms]]"
}
set path "$::env(OUTPUT_DIR)/tt_um_wasm1_wafer"
write_db $path.odb
write_def $path.def
write_verilog $path.nl.v
write_verilog -include_pwr_gnd $path.pnl.v
exit
