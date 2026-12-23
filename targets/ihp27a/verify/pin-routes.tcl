# SPDX-License-Identifier: Apache-2.0
# Load the two local wires into the existing block before the routing checks.
set work $::env(OUTPUT_DIR)
set path "$work/tt_um_wasm1_wafer"
read_db $path.odb
set block [ord::get_db_block]
set tech [ord::get_db_tech]
set f [open "$work/links.def" r]
set enc [odb::new_dbWireEncoder]
set active 0
foreach line [split [read $f] "\n"] {
    if {[regexp {^ +\- (\S+) } $line -> name]} {
        if {$active} {odb::dbWireEncoder_end $enc}
        set n [$block findNet $name]
        if {$n eq "NULL" || [$n getWire] ne "NULL"} {error "Unexpected net or preexisting wire for $name"}
        set wire [odb::dbWire_create $n]
        odb::dbWireEncoder_begin $enc $wire
        set active 1
    } elseif {[regexp {^ +(\+ ROUTED|NEW) (Metal[1-4]) \( (\d+) (\d+) \) (.+)$} $line -> mode layer x y rest]} {
        set layerObj [$tech findLayer $layer]
        odb::dbWireEncoder_newPath $enc $layerObj ROUTED
        odb::dbWireEncoder_addPoint $enc $x $y
        if {[regexp {^\( ([0-9*]+) ([0-9*]+) \)} $rest -> u v]} {
            if {$u eq "*"} {set u $x}
            if {$v eq "*"} {set v $y}
            odb::dbWireEncoder_addPoint $enc $u $v
        } elseif {[regexp {^(Via\S+)} $rest -> master]} {
            odb::dbWireEncoder_addTechVia $enc [$tech findVia $master]
        } elseif {[regexp {^RECT \( (-?\d+) (-?\d+) (-?\d+) (-?\d+) \)} $rest -> a b c d]} {
            odb::dbWireEncoder_addRect $enc $a $b $c $d
        } else {error "Bad wiring $line"}
    } elseif {$active && $line ne "" && ![string match "END *" $line]} {error "Unrecognized $line"}
}
close $f
odb::dbWireEncoder_end $enc
odb::delete_dbWireEncoder $enc
check_placement -verbose
set block [ord::get_db_block]
set buf [[$block findInst _11667_] findITerm Y]
set shortnet [$buf getNet]
foreach n [list $shortnet [$block findNet _03231_]] {
    if {[$n getWire] eq "NULL"} {error "Missing connection"}
    puts "Wired [$n getName] to [llength [$n getITerms]] pins"
}
if {![design_is_routed]} {error "There are unrouted nets"}
write_def $path.def
write_db $path.odb
write_verilog $path.nl.v
write_verilog -include_pwr_gnd $path.pnl.v
exit
