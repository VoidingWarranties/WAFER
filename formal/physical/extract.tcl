# SPDX-License-Identifier: Apache-2.0
# Extract devices from the stream itself. Do not read DEF/LEF or reference .mag cells.
set name $::env(ROUTE_TOP)
set root $::env(PDK_ROOT)/sky130A
drc off
crashbackups disable
locking disable
gds polygon subcells false
gds read $::env(WAFER_VIEWS)/$name.gds
# Port order only. Leave the cell interiors in the extraction.
readspice $root/libs.ref/sky130_fd_sc_hd/spice/sky130_fd_sc_hd.spice
load $name -dereference
select top cell
extract do local
extract no capacitance
extract no coupling
extract no resistance
extract no adjust
extract unique all
extract all
ext2spice lvs
ext2spice -o stream.spice $name.ext
feedback save feedback.txt
puts stdout "WAFER_EXTRACTION_COMPLETE"
quit -noprompt
