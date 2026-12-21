# SPDX-License-Identifier: Apache-2.0
# Invoke from the project root, e.g. make -f formal/Makefile pilot
SHELL := /bin/bash
LIBERTY ?= $(PDK_ROOT)/sky130A/libs.ref/sky130_fd_sc_hd/lib/sky130_fd_sc_hd__tt_025C_1v80.lib
B := build/rocq
V := $(B)/WAFER
P := $(B)/pilot
D := $(B)/deps
LOAD := -R $(D)/koika/coq Koika -R $(D)/wasm/theories Wasm -Q $(V) WAFER
FLAGS := -q -w -notation-overridden,-abstract-large-number
KC := $(D)/koika/coq/CompilerCorrectness/Correctness.vo
WC := $(D)/wasm/theories/interp_instantiate_sound.vo
JOBS ?= 2
.DEFAULT_GOAL := pilot
.PHONY: dependencies libraries pilot audit
.DELETE_ON_ERROR:

dependencies:
	formal/scripts/dependencies.sh

libraries: dependencies
	JOBS=$(JOBS) formal/scripts/libraries.sh

$(KC): | dependencies
	JOBS=$(JOBS) formal/scripts/libraries.sh koika

$(WC): formal/patches/wasm.patch formal/patches/wasm-induction.patch formal/patches/wasm-mvp.patch | dependencies
	JOBS=$(JOBS) formal/scripts/libraries.sh wasm

$(V) $(P):
	mkdir -p $@

$(P)/mapped.v: formal/pilot/add.v $(LIBERTY) | $(P)
	test -f "$(LIBERTY)"
	yosys -ql $(P)/synth.log -p "read_verilog $<; synth -top slice -noabc; abc -liberty $(LIBERTY); clean; write_verilog -noattr -noexpr $@; write_json $(P)/mapped.json"

$(P)/add.wasm: formal/pilot/add.wat | $(P)
	wat2wasm $< -o $@

$(V)/PilotFiles.v: formal/pilot/embed.py $(P)/mapped.v $(P)/add.wasm | $(V)
	python3 $< $(P) > $@

$(V)/%.v: formal/theories/%.v | $(V)
	cp $< $@

.PRECIOUS: $(V)/%.v formal/theories/%.v
$(V)/%.vo: $(V)/%.v
	coqc $(FLAGS) $(LOAD) $<

$(V)/Slice.vo: $(KC)
$(V)/Gates.vo: $(V)/PilotFiles.vo $(V)/Miter.vo $(V)/Slice.vo
$(V)/WasmPilot.vo: $(V)/PilotFiles.vo $(WC)
$(V)/Pilot.vo: $(V)/Gates.vo $(V)/WasmPilot.vo $(V)/Wire.vo $(V)/Ripple.vo
pilot: $(V)/Pilot.vo
.PHONY: assumptions
assumptions: pilot $(V)/Assumptions.v
	coqc $(FLAGS) $(LOAD) $(V)/Assumptions.v > $(P)/assumptions.log
	python3 formal/scripts/assumptions.py formal/pilot/assumptions.txt $(P)/assumptions.log 3
audit: assumptions
	coqchk -silent $(LOAD) WAFER.Pilot

HD := $(PDK_ROOT)/sky130A/libs.ref/sky130_fd_sc_hd/verilog
.PHONY: pilot-sim
pilot-sim: $(V)/PilotFiles.v
	sed 's/module slice(/module mutated(/' $(P)/mutant.v >$(P)/mutated.v
	iverilog -g2012 -DFUNCTIONAL -DUNIT_DELAY= -s pilot_tb -o $(P)/sim \
	  $(HD)/primitives.v $(HD)/sky130_fd_sc_hd.v $(P)/mapped.v $(P)/mutated.v formal/pilot/tb.v
	vvp $(P)/sim

$(V)/%.v: formal/rtl/%.v | $(V)
	cp $< $@
$(V)/Hardware.vo: $(D)/koika/coq/Frontend.vo
$(D)/koika/coq/Frontend.vo: | $(KC)
$(V)/States.vo: $(V)/Hardware.vo
$(V)/Integer.vo $(V)/Floating.vo: $(V)/States.vo
$(V)/Numeric.vo: $(V)/Integer.vo $(V)/Floating.vo
$(V)/Assumptions.vo: $(V)/Pilot.vo
$(V)/Transfer.vo: $(V)/States.vo
$(V)/Decoder.vo: $(V)/Transfer.vo $(V)/Numeric.vo
$(V)/Control.vo: $(V)/Decoder.vo
$(V)/Processor.vo: $(V)/Control.vo
$(B)/circuit.ml: formal/rtl/Extract.v $(V)/Processor.vo
	cp $< $(B)/Extract.v
	cd $(B) && coqc -q -R deps/koika/coq Koika -Q WAFER WAFER Extract.v

$(B)/emit: $(B)/circuit.ml formal/rtl/emit.ml
	cp formal/rtl/emit.ml $(B)/
	cd $(B) && ocamlfind ocamlopt -package zarith -linkpkg -w -3 -o emit circuit.mli circuit.ml emit.ml

$(B)/wafer.v: $(B)/emit
	$< >$@

$(B)/numeric.v: $(B)/emit
	$< --numeric >$@

.PHONY: rtl
rtl: $(B)/wafer.v $(B)/numeric.v

TOP := tt_um_wasm1_wafer
RUN := $(B)/build
.PHONY: rtl-lint sim numeric integration differential limits spec testfloat
rtl-lint: rtl
	verilator --lint-only -Wall -Wno-DECLFILENAME --top-module $(TOP) $(B)/wafer.v
	verilator --lint-only -Wall -Wno-DECLFILENAME --top-module wasm_numeric $(B)/numeric.v
	iverilog -g2005 -Wall -tnull -s $(TOP) $(B)/wafer.v

$(RUN)/num/Vwasm_numeric: $(B)/numeric.v test/numeric.cpp
	mkdir -p $(RUN)
	verilator -cc --exe --build -j $(JOBS) -CFLAGS "-std=c++20" --Mdir $(RUN)/num \
	  --top-module wasm_numeric $< $(abspath test/numeric.cpp)

$(RUN)/rtl/libwafer.so: $(B)/wafer.v test/pins.cpp
	mkdir -p $(RUN)
	verilator -cc --exe --build -j $(JOBS) -CFLAGS "-fPIC" -LDFLAGS "-shared" \
	  --Mdir $(RUN)/rtl --top-module $(TOP) $< $(abspath test/pins.cpp) -o libwafer.so

# Test regenerated RTL without replacing the checked-in build's reports.
$(B)/tools/run.py: tools/run.py
	mkdir -p $(B)/tools
	cp $< $@

sim: $(RUN)/rtl/libwafer.so $(B)/tools/run.py
numeric: $(RUN)/num/Vwasm_numeric
	$< $(N)
testfloat: $(RUN)/num/Vwasm_numeric
	cd $(B) && python3 ../../test/testfloat.py --level 1
integration differential limits: sim
	cd $(B) && PYTHONPATH=tools:../../tools:../../board python3 ../../test/$@.py
spec: sim
	test -d "$(CORE)"
	cd $(B) && PYTHONPATH=tools:../../tools python3 ../../test/spec.py "$(abspath $(CORE))"
.PHONY: rtl-equiv
rtl-equiv: $(B)/wafer.v
	python3 formal/scripts/rtl_compare.py
	python3 formal/scripts/rtl_compare.py --mutate

.PHONY: synth
synth: $(B)/wafer.v
	test -f "$(LIBERTY)"
	yosys -ql $(B)/synth.log -p 'read_verilog $<; synth -flatten -top $(TOP) -noabc; dfflibmap -liberty $(LIBERTY); abc -liberty $(LIBERTY); clean; stat -liberty $(LIBERTY); write_verilog -noattr -noexpr $(B)/mapped.v'
	grep -A2 'Chip area' $(B)/synth.log
$(V)/ProcessorAudit.vo: $(V)/Combinational.vo
.PHONY: rtl-check processor-audit
rtl-check: rtl-lint
	cmp $(B)/wafer.v src/wafer.v
	cmp $(B)/numeric.v formal/rtl/numeric_test.v
processor-audit: $(V)/Combinational.vo $(V)/ProcessorAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/ProcessorAudit.v >$(B)/processor-assumptions.log
	python3 formal/scripts/assumptions.py formal/rtl/assumptions.txt $(B)/processor-assumptions.log 6
	coqchk -silent $(LOAD) WAFER.Combinational

$(V)/BootDecode.vo: $(V)/Reader.vo $(WC)

$(V)/BootFiles.v: formal/scripts/embed_boot.py boot/prepare.json boot/prepare.wasm tools/boot.py | $(V)
	PYTHONPATH=tools python3 $< >$@
$(V)/BootImage.vo: $(V)/BootDecode.vo $(V)/BootFiles.vo
$(V)/BootInstance.vo: $(V)/BootImage.vo

.PHONY: boot-audit
boot-audit: $(V)/BootInstance.vo $(V)/BootAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/BootAudit.v > $(B)/boot-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/boot-assumptions.log 4
	coqchk -silent $(LOAD) WAFER.BootInstance
$(V)/GuardBits.v: $(V)/Handoff.vo formal/scripts/guard.py boot/prepare.wasm boot/prepare.json tools/boot.py
	PYTHONPATH=tools python3 formal/scripts/guard.py
$(B)/guard_table.vh: $(V)/GuardBits.v
	test -f $@ || PYTHONPATH=tools python3 formal/scripts/guard.py
.PHONY: guard-table
guard-table: $(V)/GuardBits.vo $(B)/guard_table.vh
	cmp $(B)/guard_table.vh fpga/guard_table.vh

.PHONY: guard-audit
guard-audit: guard-table $(V)/Transactions.vo $(V)/GuardAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/GuardAudit.v > $(B)/guard-assumptions.log
	python3 formal/scripts/assumptions.py formal/rtl/assumptions.txt $(B)/guard-assumptions.log 13
	coqchk -silent $(LOAD) WAFER.GuardBits WAFER.Transactions

$(V)/Transactions.vo: $(V)/Wire.vo
$(V)/Combinational.vo: $(V)/Processor.vo
$(V)/Blast.vo: $(V)/Combinational.vo
$(V)/Symbolic.vo: $(V)/Blast.vo
$(V)/Aig.vo: $(V)/Symbolic.vo
$(V)/Pins.vo: $(V)/Symbolic.vo
$(B)/reference.ml: formal/gates/ExtractPins.v $(V)/Pins.vo
	cp $< $(B)/
	cd $(B) && coqc -q -R deps/koika/coq Koika -Q WAFER WAFER ExtractPins.v
$(B)/nodes: $(B)/reference.ml formal/gates/nodes.ml
	cp formal/gates/nodes.ml $(B)/
	cd $(B) && ocamlfind ocamlopt -package zarith -linkpkg -w -3 -o nodes reference.mli reference.ml nodes.ml
$(B)/source.aig: $(B)/nodes
	$< > $@
$(V)/Cut.vo: $(V)/Aig.vo $(V)/Pins.vo
$(V)/GraphData.v: $(B)/source.aig formal/gates/embed.py
	python3 formal/gates/embed.py $< > $@
$(V)/Reference.vo: $(V)/Cut.vo $(V)/GraphData.vo

.PHONY: reference-audit
reference-audit: $(V)/Reference.vo $(V)/ReferenceAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/ReferenceAudit.v > $(B)/reference-assumptions.log
	python3 formal/scripts/assumptions.py formal/gates/reference-axioms.txt $(B)/reference-assumptions.log 5
	coqchk -bytecode-compiler yes -silent $(LOAD) WAFER.Reference
$(V)/Resolution.vo: $(V)/Aig.vo
$(V)/Compare.vo: $(V)/Reference.vo $(V)/Resolution.vo

PLUG := $(B)/plugins/wafer_data
$(PLUG)/wafer_data.cmxs: formal/gates/wafer_data.mlg formal/gates/META
	mkdir -p $(PLUG)
	cp $^ $(PLUG)/
	cd $(PLUG) && coqpp wafer_data.mlg && ocamlfind ocamlopt -thread -rectypes -package coq-core.vernac -shared -o wafer_data.cmxs wafer_data.ml

$(V)/GateInstance.vo: $(V)/Compare.vo $(V)/GateData.vo
$(V)/GateData.vo: $(PLUG)/wafer_data.cmxs
export OCAMLPATH := $(abspath $(B)/plugins):$(OCAMLPATH)
$(V)/CellLogic.vo: $(V)/Cut.vo
$(V)/Powered.vo: $(V)/CellLogic.vo
$(V)/Format.vo: $(V)/Powered.vo $(V)/Resolution.vo
SKY_TT := $(PDK_ROOT)/sky130A/libs.ref/sky130_fd_sc_hd/lib/sky130_fd_sc_hd__tt_025C_1v80.lib
$(V)/SkyCells.v: formal/gates/catalog.py formal/gates/sky130.json formal/gates/netlist.py $(SKY_TT) | $(V)
	python3 $< $(SKY_TT) >$@
$(V)/SkyCells.vo: $(V)/Format.vo
$(V)/PowerData.vo: $(PLUG)/wafer_data.cmxs
$(V)/PowerModel.vo: $(V)/PowerData.vo $(V)/SkyCells.vo
$(V)/PowerInstance.vo: $(V)/PowerModel.vo $(V)/GateInstance.vo
# Keep the exact original header and cell names when replaying the pinned route.
ROUTE_TOP = $(if $(filter tt_um_wasm1_sable.v,$(notdir $(PNL))),tt_um_wasm1_sable,$(TOP))
export ROUTE_TOP
$(V)/RouteName.v: FORCE | $(V)
	@printf '%s\n' 'From Coq Require Import String.' 'Definition route_top := "$(ROUTE_TOP)"%string.' >$@.tmp
	@if cmp -s $@.tmp $@; then rm -f $@.tmp; else mv $@.tmp $@; fi
$(V)/Exact.vo: $(V)/Format.vo $(V)/RouteName.vo
$(V)/ExactInstance.vo: $(V)/PowerModel.vo $(V)/Exact.vo
$(V)/Structure.vo: $(V)/Exact.vo
$(V)/StructureInstance.vo: $(V)/PowerModel.vo $(V)/Structure.vo
$(V)/Boundary.vo: $(V)/Powered.vo
$(V)/Sequential.vo: $(V)/Boundary.vo
$(V)/Routed.vo: $(V)/PowerInstance.vo $(V)/StructureInstance.vo $(V)/ExactInstance.vo $(V)/Sequential.vo

EQ := $(B)/equiv
CADICAL ?= $(D)/cadical
PNL ?= runs/wokwi/final/pnl/$(TOP).pnl.v
.PHONY: macro-inventory cadical-source FORCE macro-audit
cadical-source:
	formal/scripts/dependencies.sh gates

$(CADICAL)/build/libcadical.a:
	$(MAKE) -f formal/Makefile cadical-source
	cd $(CADICAL) && ./configure --quiet && $(MAKE) -j$(JOBS)

$(B)/sweep: formal/gates/sweep.cpp $(CADICAL)/build/libcadical.a
	test "$$(git -C $(CADICAL) rev-parse HEAD)" = f13d74439a5b5c963ac5b02d05ce93a8098018b8
	$(CXX) -std=c++17 -O3 -Wall -Wextra -I$(CADICAL)/src $< $(CADICAL)/build/libcadical.a -o $@

# Compare bytes even if a file at a different path has an older timestamp.
$(EQ)/input.pnl.v: FORCE
	mkdir -p $(EQ)
	test -f "$(PNL)"
	cmp -s "$(PNL)" $@ || cp "$(PNL)" $@

$(V)/PowerData.v $(V)/GateData.v &: $(EQ)/input.pnl.v $(B)/sweep $(B)/source.aig $(wildcard formal/gates/*.py) formal/gates/sky130.json $(SKY_TT)
	SWEEP="$(abspath $(B)/sweep)" python3 formal/gates/prepare.py $< $(SKY_TT) --out $(EQ)
	cp $(EQ)/PowerData.v $(EQ)/GateData.v $(V)/

macro-inventory: $(V)/PowerData.v $(V)/GateData.v
	cmp "$(PNL)" $(EQ)/input.pnl.v
	cat $(EQ)/inputs.json

$(V)/Faults.vo: $(V)/Routed.vo
.PHONY: macro-report
macro-report: macro-inventory $(V)/Faults.vo $(V)/RoutedAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/RoutedAudit.v >$(B)/routed-assumptions.log
	python3 formal/scripts/assumptions.py formal/gates/axioms.txt $(B)/routed-assumptions.log 8
macro-audit: macro-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.Faults >$(B)/routed-replay.log 2>&1 || { tail -20 $(B)/routed-replay.log; exit 1; }
	tail -1 $(B)/routed-replay.log
$(V)/Trajectory.vo: $(V)/Switch.vo
$(V)/Settled.vo: $(V)/Trajectory.vo
$(V)/StaticCell.vo: $(V)/Settled.vo $(V)/Format.vo
$(V)/BlockData.vo: $(V)/Format.vo
$(V)/PowerData.vo: $(V)/BlockData.vo
$(V)/Latch.vo: $(V)/StaticCell.vo
$(V)/Capture.vo: $(V)/Latch.vo
$(V)/Spice.vo: $(V)/Capture.vo $(V)/BlockData.vo $(V)/Exact.vo
SPICE_HD := $(PDK_ROOT)/sky130A/libs.ref/sky130_fd_sc_hd/spice/sky130_fd_sc_hd.spice
$(V)/DeviceData.v: formal/devices/embed_spice.py formal/gates/evidence.py $(SPICE_HD) | $(V)
	PYTHONPATH=formal/gates python3 $< $(SPICE_HD) $(B)/devices >$@
$(V)/DeviceData.vo: $(PLUG)/wafer_data.cmxs $(V)/BlockData.vo
$(V)/DeviceContracts.vo: $(V)/Spice.vo
$(V)/DeviceInstance.vo: $(V)/DeviceContracts.vo $(V)/SkyCells.vo $(V)/DeviceData.vo
$(V)/DeviceFaults.vo: $(V)/DeviceInstance.vo
.PHONY: device-report device-audit
device-report: $(V)/DeviceFaults.vo $(V)/DeviceAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/DeviceAudit.v >$(B)/device-assumptions.log
	python3 formal/scripts/assumptions.py formal/devices/axioms.txt $(B)/device-assumptions.log 14
device-audit: device-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.DeviceFaults >$(B)/device-replay.log 2>&1 || { tail -20 $(B)/device-replay.log; exit 1; }
	tail -1 $(B)/device-replay.log
$(V)/Contact.vo: $(V)/Format.vo
$(V)/Connectivity.vo: $(V)/Contact.vo
$(V)/BlockFile.vo: $(V)/Format.vo
$(V)/GdsStream.vo: $(V)/BlockFile.vo $(V)/RouteName.vo

GEO := $(B)/geometry
GDS ?= runs/wokwi/final/gds/$(TOP).gds
GDS_HD := $(PDK_ROOT)/sky130A/libs.ref/sky130_fd_sc_hd/gds/sky130_fd_sc_hd.gds
$(GEO)/chip.gds: FORCE
	mkdir -p $(GEO)
	test -f "$(GDS)"
	cmp -s "$(GDS)" $@ || cp "$(GDS)" $@
$(V)/GdsChip.v: $(GEO)/chip.gds formal/layout/embed_gds.py formal/gates/evidence.py | $(V)
	PYTHONPATH=formal/gates python3 formal/layout/embed_gds.py $< $(GEO) chip >$@
$(V)/GdsCells.v: $(GDS_HD) formal/layout/embed_gds.py formal/gates/evidence.py | $(V)
	PYTHONPATH=formal/gates python3 formal/layout/embed_gds.py $< $(GEO) pdk >$@
$(V)/GdsCells.vo $(V)/GdsChip.vo: $(V)/BlockFile.vo $(PLUG)/wafer_data.cmxs
$(V)/GdsElement.vo: $(V)/GdsStream.vo
$(V)/Manhattan.vo: $(V)/GdsElement.vo $(V)/Contact.vo
$(V)/Clip.vo: $(V)/Manhattan.vo
$(V)/LeafGeometry.vo: $(V)/Clip.vo
$(V)/LeafWire.vo: $(V)/LeafGeometry.vo $(V)/Connectivity.vo $(V)/DeviceContracts.vo
$(V)/DevicesFromMask.vo: $(V)/LeafWire.vo
$(GEO)/masks.ml: formal/layout/ExportMasks.v $(V)/DevicesFromMask.vo $(V)/SkyCells.vo
	mkdir -p $(GEO)
	cp $< $(GEO)/
	cd $(GEO) && coqc -q -w -notation-overridden -R ../deps/koika/coq Koika -Q ../WAFER WAFER ExportMasks.v
GEOOPT := ocamlfind ocamlopt -thread -rectypes -package zarith,coq-core.kernel -w -3
$(GEO)/masks.cmx: $(GEO)/masks.ml
	cd $(GEO) && $(GEOOPT) -c masks.mli masks.ml
$(GEO)/input.cmx: formal/layout/input.ml
	mkdir -p $(GEO)
	cp $< $(GEO)/
	cd $(GEO) && $(GEOOPT) -c input.ml
$(GEO)/dump: formal/layout/dump.ml $(GEO)/input.cmx $(GEO)/masks.cmx
	cp $< $(GEO)/
	cd $(GEO) && $(GEOOPT) -linkpkg -o dump masks.cmx input.cmx dump.ml
$(GEO)/leaves.txt: $(GEO)/dump $(SPICE_HD) $(GDS_HD)
	$< $(GDS_HD) $(SPICE_HD) >$@
$(V)/LeafData.v: formal/layout/leaf_hints.py $(GEO)/leaves.txt formal/gates/evidence.py | $(V)
	PYTHONPATH=formal/gates python3 $< $(GEO)/leaves.txt $(GEO)/forests >$@
$(V)/LeafData.vo: $(V)/Format.vo $(PLUG)/wafer_data.cmxs
$(V)/LeafSummary.vo: $(V)/DevicesFromMask.vo
$(V)/CellLibrary.vo: $(V)/LeafSummary.vo $(V)/DeviceInstance.vo $(V)/GdsCells.vo $(V)/LeafData.vo
.PHONY: cells-report cells-audit
cells-report: $(V)/CellLibrary.vo $(V)/CellAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/CellAudit.v >$(B)/cell-assumptions.log
	python3 formal/scripts/assumptions.py formal/layout/cell-axioms.txt $(B)/cell-assumptions.log 16
cells-audit: cells-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.CellLibrary >$(B)/cell-replay.log 2>&1 || { tail -20 $(B)/cell-replay.log; exit 1; }
	tail -1 $(B)/cell-replay.log
$(V)/Sites.vo: $(V)/LeafSummary.vo
$(V)/NetNames.vo: $(V)/Sites.vo
$(V)/Pads.vo: $(V)/NetNames.vo
$(V)/Assembly.vo: $(V)/Pads.vo

$(GEO)/layout.ml: formal/layout/ExportScene.v $(V)/Assembly.vo $(V)/SkyCells.vo
	mkdir -p $(GEO)
	cp $< $(GEO)/
	cd $(GEO) && coqc -q -w -notation-overridden -R ../deps/koika/coq Koika -Q ../WAFER WAFER ExportScene.v
$(GEO)/layout.cmx: $(GEO)/layout.ml
	cd $(GEO) && $(GEOOPT) -c layout.mli layout.ml
$(GEO)/export: formal/layout/export.ml $(GEO)/input.cmx $(GEO)/layout.cmx
	cp $< $(GEO)/
	cd $(GEO) && $(GEOOPT) -linkpkg -o export layout.cmx input.cmx export.ml
$(V)/Hierarchy.vo: $(V)/Assembly.vo
$(V)/Layout.vo: $(V)/Hierarchy.vo
$(GEO)/forest: formal/layout/forest.cpp
	mkdir -p $(GEO)
	$(CXX) -std=c++17 -O3 -Wall -Wextra $< -o $@
$(GEO)/hints.bin: $(GEO)/export $(GEO)/forest $(GEO)/chip.gds $(GDS_HD) $(SPICE_HD) $(V)/PowerData.v $(V)/LeafData.v
	set -o pipefail; ulimit -s 65536; $(GEO)/export $(GEO)/chip.gds $(GDS_HD) $(SPICE_HD) $(GEO)/forests $(EQ) | $(GEO)/forest >$@
$(V)/ForestData.v: $(GEO)/hints.bin formal/layout/embed_forest.py formal/gates/evidence.py | $(V)
	PYTHONPATH=formal/gates python3 formal/layout/embed_forest.py $(GEO) >$@
$(V)/ForestData.vo: $(PLUG)/wafer_data.cmxs $(V)/BlockData.vo
$(V)/LayoutInstance.vo: $(V)/Layout.vo $(V)/CellLibrary.vo $(V)/PowerModel.vo $(V)/GdsChip.vo $(V)/ForestData.vo
$(V)/LayoutFaults.vo: $(V)/Layout.vo

$(V)/Silicon.vo: $(V)/LayoutInstance.vo $(V)/Routed.vo
.PHONY: layout-report layout-audit layout-negative silicon-report silicon-audit
layout-negative: $(GEO)/hints.bin formal/layout/faults.py
	ulimit -s 65536; python3 formal/layout/faults.py $(GEO) $(GDS_HD) $(SPICE_HD) $(EQ)
layout-report: $(V)/LayoutInstance.vo $(V)/LayoutFaults.vo $(V)/LayoutAudit.v
	cmp "$(PNL)" $(EQ)/input.pnl.v
	cmp "$(GDS)" $(GEO)/chip.gds
	sha256sum -c $(GEO)/chip.sha256 $(GEO)/pdk.sha256
	coqc $(FLAGS) $(LOAD) $(V)/LayoutAudit.v >$(B)/layout-assumptions.log
	python3 formal/scripts/assumptions.py formal/layout/axioms.txt $(B)/layout-assumptions.log 16
layout-audit: layout-report layout-negative
	coqchk -bytecode-compiler yes $(LOAD) WAFER.LayoutInstance WAFER.LayoutFaults >$(B)/layout-replay.log 2>&1 || { tail -20 $(B)/layout-replay.log; exit 1; }
	tail -1 $(B)/layout-replay.log
silicon-report: macro-report device-report cells-report layout-report $(V)/Silicon.vo $(V)/SiliconAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/SiliconAudit.v >$(B)/silicon-assumptions.log
	python3 formal/scripts/assumptions.py formal/layout/silicon-axioms.txt $(B)/silicon-assumptions.log 1
silicon-audit: silicon-report layout-negative
	coqchk -bytecode-compiler yes $(LOAD) WAFER.Silicon WAFER.Faults WAFER.LayoutFaults WAFER.DeviceFaults >$(B)/silicon-replay.log 2>&1 || { tail -20 $(B)/silicon-replay.log; exit 1; }
	tail -1 $(B)/silicon-replay.log
$(V)/Words.vo: $(V)/Blast.vo
$(V)/Mirror.vo: $(V)/Words.vo
$(V)/Logic.v: formal/scripts/mirror.py $(wildcard formal/rtl/*.v) | $(V)
	python3 $< >$@
$(V)/Logic.vo: $(V)/Mirror.vo
$(V)/Clock.vo: $(V)/Logic.vo
$(V)/Cycle.vo: $(V)/Clock.vo
$(V)/PhysicalState.vo: $(V)/Cycle.vo $(V)/Symbolic.vo
$(V)/Peripheral.vo: $(V)/PhysicalState.vo $(V)/Transactions.vo
$(V)/Closed.vo: $(V)/Peripheral.vo
$(V)/Snapshot.vo: $(V)/Closed.vo
$(V)/SampleImage.vo: $(V)/BootDecode.vo $(V)/WasmPilot.vo
$(V)/FullAdd.vo: $(V)/SampleImage.vo $(V)/Snapshot.vo
$(V)/GateDialogue.vo: $(V)/Closed.vo $(V)/Sequential.vo
$(V)/MacroAdd.vo: $(V)/FullAdd.vo $(V)/GateDialogue.vo $(V)/Routed.vo
.PHONY: clock-report clock-audit add-report add-audit
clock-report: $(V)/Addresses.vo $(V)/Snapshot.vo $(V)/FullAdd.vo $(V)/ClockAudit.v $(V)/FullAddAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/ClockAudit.v >$(B)/clock-assumptions.log
	python3 formal/scripts/assumptions.py /dev/null $(B)/clock-assumptions.log 31
	coqc $(FLAGS) $(LOAD) $(V)/FullAddAudit.v >$(B)/example-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/example-assumptions.log 6
clock-audit: clock-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.FullAdd WAFER.Addresses >$(B)/clock-replay.log 2>&1 || { tail -20 $(B)/clock-replay.log; exit 1; }
	tail -1 $(B)/clock-replay.log
add-report: $(V)/MacroAdd.vo $(V)/MacroAddAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/MacroAddAudit.v >$(B)/macro-add-assumptions.log
	python3 formal/scripts/assumptions.py formal/add-assumptions.txt $(B)/macro-add-assumptions.log 4
add-audit: add-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.MacroAdd >$(B)/macro-add-replay.log 2>&1 || { tail -20 $(B)/macro-add-replay.log; exit 1; }
	tail -1 $(B)/macro-add-replay.log
$(V)/Addresses.vo: $(V)/Cycle.vo
.PHONY: upstream
upstream: dependencies
	JOBS=$(JOBS) formal/scripts/upstream.sh
$(D)/wasm/theories/operations.vo: | $(WC)
$(V)/ModelExamples.vo: $(D)/wasm/theories/operations.vo | $(WC)
$(V)/ModelReview.vo: $(V)/ModelExamples.vo
.PHONY: model-report model-audit
model-report: $(V)/ModelReview.vo $(V)/ModelAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/ModelAudit.v >$(B)/model-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/model-assumptions.log 10
model-audit: model-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.ModelReview >$(B)/model-replay.log 2>&1 || { tail -20 $(B)/model-replay.log; exit 1; }
	tail -1 $(B)/model-replay.log
$(V)/Linear.vo: $(V)/Snapshot.vo $(V)/ModelReview.vo
$(V)/Payload.vo: $(V)/Linear.vo $(V)/Addresses.vo
$(V)/LoadWord.vo: $(V)/Payload.vo
$(V)/MemoryPort.vo: $(V)/LoadWord.vo
$(V)/MemoryStep.vo: $(V)/MemoryPort.vo
.PHONY: memory-report memory-audit
memory-report: $(V)/MemoryStep.vo $(V)/MemoryAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/MemoryAudit.v >$(B)/memory-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/memory-assumptions.log 17
memory-audit: memory-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.MemoryStep >$(B)/memory-replay.log 2>&1 || { tail -20 $(B)/memory-replay.log; exit 1; }
	tail -1 $(B)/memory-replay.log
$(V)/BusStep.vo: $(V)/Snapshot.vo $(V)/Addresses.vo
$(V)/SiliconAdd.vo: $(V)/Silicon.vo $(V)/MacroAdd.vo
.PHONY: release-report release-audit
release-report: $(V)/SiliconAdd.vo $(V)/SiliconAddAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/SiliconAddAudit.v >$(B)/release-assumptions.log
	python3 formal/scripts/assumptions.py formal/release/assumptions.txt $(B)/release-assumptions.log 1
release-audit: rtl-check silicon-report add-report release-report layout-negative
	coqchk -bytecode-compiler yes $(LOAD) WAFER.SiliconAdd WAFER.Faults WAFER.LayoutFaults WAFER.DeviceFaults >$(B)/release-replay.log 2>&1 || { tail -20 $(B)/release-replay.log; exit 1; }
	tail -1 $(B)/release-replay.log
$(V)/Path.vo: $(V)/BusStep.vo
$(V)/Packet.vo: $(V)/Path.vo
$(V)/Octets.vo: $(V)/Packet.vo
$(V)/ReadPacket.vo: $(V)/Octets.vo
$(V)/WritePacket.vo: $(V)/Octets.vo
.PHONY: packet-report packet-audit
packet-report: $(V)/ReadPacket.vo $(V)/WritePacket.vo $(V)/PacketAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/PacketAudit.v >$(B)/packet-assumptions.log
	python3 formal/scripts/assumptions.py /dev/null $(B)/packet-assumptions.log 9
packet-audit: packet-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.ReadPacket WAFER.WritePacket >$(B)/packet-replay.log 2>&1 || { tail -20 $(B)/packet-replay.log; exit 1; }
	tail -1 $(B)/packet-replay.log
$(V)/Machine.vo: $(V)/ReadPacket.vo $(V)/WritePacket.vo
$(V)/StackPort.vo: $(V)/Machine.vo $(V)/MemoryStep.vo
$(V)/MemoryRun.vo: $(V)/StackPort.vo
$(V)/PageRun.vo: $(V)/MemoryRun.vo
.PHONY: memory-run-report memory-run-audit
memory-run-report: $(V)/PageRun.vo $(V)/MemoryRunAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/MemoryRunAudit.v >$(B)/memory-run-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/memory-run-assumptions.log 9
memory-run-audit: memory-run-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.PageRun >$(B)/memory-run-replay.log 2>&1 || { tail -20 $(B)/memory-run-replay.log; exit 1; }
	tail -1 $(B)/memory-run-replay.log
$(V)/CodePort.vo: $(V)/Machine.vo $(V)/Reader.vo
$(V)/LebDigits.vo: $(V)/CodePort.vo
$(V)/LebStep.vo: $(V)/LebDigits.vo
$(V)/LebExtend.vo: $(V)/LebStep.vo
$(V)/LebRun.vo: $(V)/LebExtend.vo
.PHONY: leb-report leb-audit
leb-report: $(V)/LebRun.vo $(V)/LebAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/LebAudit.v >$(B)/leb-assumptions.log
	python3 formal/scripts/assumptions.py /dev/null $(B)/leb-assumptions.log 8
leb-audit: leb-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.LebRun >$(B)/leb-replay.log 2>&1 || { tail -20 $(B)/leb-replay.log; exit 1; }
	tail -1 $(B)/leb-replay.log
$(V)/Choice.vo: $(V)/LebRun.vo
$(V)/Prefix.vo: $(V)/Choice.vo
$(V)/Dispatch.vo: $(V)/Prefix.vo
$(V)/Pop.vo: $(V)/Dispatch.vo $(V)/StackPort.vo
$(V)/Operands.vo: $(V)/Pop.vo
$(V)/MemoryOperands.vo: $(V)/Operands.vo
$(V)/Retire.vo: $(V)/Operands.vo
$(V)/MemoryEntry.vo: $(V)/MemoryOperands.vo $(V)/Retire.vo $(V)/MemoryRun.vo
$(V)/MemoryInstruction.vo: $(V)/MemoryEntry.vo
.PHONY: instruction-report instruction-audit
instruction-report: $(V)/MemoryInstruction.vo $(V)/InstructionAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/InstructionAudit.v >$(B)/instruction-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/instruction-assumptions.log 12
instruction-audit: instruction-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.MemoryInstruction >$(B)/instruction-replay.log 2>&1 || { tail -20 $(B)/instruction-replay.log; exit 1; }
	tail -1 $(B)/instruction-replay.log
$(V)/PageEntry.vo: $(V)/MemoryEntry.vo
$(V)/PageInstruction.vo: $(V)/PageEntry.vo $(V)/PageRun.vo
.PHONY: pages-report pages-audit
pages-report: $(V)/PageInstruction.vo $(V)/PageAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/PageAudit.v >$(B)/pages-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/pages-assumptions.log 4
pages-audit: pages-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.PageInstruction >$(B)/pages-replay.log 2>&1 || { tail -20 $(B)/pages-replay.log; exit 1; }
	tail -1 $(B)/pages-replay.log
$(V)/NumericPath.vo: $(V)/Retire.vo
$(V)/NumericExit.vo: $(V)/NumericPath.vo
$(V)/NumericEntry.vo: $(V)/NumericExit.vo
$(V)/NumericInstruction.vo: $(V)/NumericEntry.vo
.PHONY: numeric-path-report numeric-path-audit
numeric-path-report: $(V)/NumericInstruction.vo $(V)/NumericPathAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/NumericPathAudit.v >$(B)/numeric-path-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/numeric-path-assumptions.log 9
numeric-path-audit: numeric-path-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.NumericInstruction >$(B)/numeric-path-replay.log 2>&1 || { tail -20 $(B)/numeric-path-replay.log; exit 1; }
	tail -1 $(B)/numeric-path-replay.log
$(V)/NumWords.vo: $(V)/NumericPath.vo
$(V)/IntegerIssue.vo: $(V)/NumWords.vo
$(V)/WasmWord.vo: $(V)/NumericInstruction.vo $(V)/IntegerIssue.vo
$(V)/Bitwise.vo: $(V)/WasmWord.vo
$(V)/WordConversion.vo: $(V)/Bitwise.vo
.PHONY: direct-report direct-audit
direct-report: $(V)/WordConversion.vo $(V)/DirectAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/DirectAudit.v >$(B)/direct-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/direct-assumptions.log 11
direct-audit: direct-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.WordConversion >$(B)/direct-replay.log 2>&1 || { tail -20 $(B)/direct-replay.log; exit 1; }
	tail -1 $(B)/direct-replay.log
$(V)/Carry.vo: $(V)/NumWords.vo
$(V)/AddClock.vo: $(V)/Carry.vo $(V)/IntegerIssue.vo
$(V)/IntegerAdd.vo: $(V)/WordConversion.vo $(V)/AddClock.vo
$(V)/Predicate.vo: $(V)/IntegerAdd.vo
$(V)/IntegerCompare.vo: $(V)/Predicate.vo
.PHONY: comparison-report comparison-audit
comparison-report: $(V)/IntegerCompare.vo $(V)/ComparisonAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/ComparisonAudit.v >$(B)/comparison-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/comparison-assumptions.log 7
comparison-audit: comparison-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.IntegerCompare >$(B)/comparison-replay.log 2>&1 || { tail -20 $(B)/comparison-replay.log; exit 1; }
	tail -1 $(B)/comparison-replay.log
$(V)/Stages.vo: $(V)/Carry.vo $(V)/IntegerIssue.vo
$(V)/Multiply.vo: $(V)/Stages.vo $(V)/IntegerAdd.vo
$(V)/LongDivision.vo: $(V)/WasmWord.vo
$(V)/DivideClock.vo: $(V)/LongDivision.vo $(V)/Stages.vo $(V)/IntegerAdd.vo
$(V)/DivControl.vo: $(V)/DivideClock.vo
$(V)/DivPath.vo: $(V)/DivControl.vo
$(V)/DivSpec.vo: $(V)/DivPath.vo $(V)/IntegerCompare.vo
.PHONY: mul-div-report mul-div-audit
mul-div-report: $(V)/Multiply.vo $(V)/DivSpec.vo $(V)/MultiplyDivideAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/MultiplyDivideAudit.v >$(B)/mul-div-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/mul-div-assumptions.log 13
mul-div-audit: mul-div-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.Multiply WAFER.DivSpec >$(B)/mul-div-replay.log 2>&1 || { tail -20 $(B)/mul-div-replay.log; exit 1; }
	tail -1 $(B)/mul-div-replay.log
$(V)/PermutationBits.vo: $(V)/WasmWord.vo $(V)/Stages.vo
$(V)/ShiftBits.vo: $(V)/PermutationBits.vo
$(V)/ShiftClock.vo: $(V)/ShiftBits.vo $(V)/DivPath.vo
$(V)/ScanBits.vo: $(V)/ShiftClock.vo
$(V)/CountClock.vo: $(V)/ScanBits.vo $(V)/Predicate.vo
.PHONY: shift-count-report shift-count-audit
shift-count-report: $(V)/CountClock.vo $(V)/ShiftCountAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/ShiftCountAudit.v >$(B)/shift-count-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/shift-count-assumptions.log 12
shift-count-audit: shift-count-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.CountClock >$(B)/shift-count-replay.log 2>&1 || { tail -20 $(B)/shift-count-replay.log; exit 1; }
	tail -1 $(B)/shift-count-replay.log
$(V)/StackPut.vo: $(V)/Retire.vo $(V)/WasmWord.vo
$(V)/Constants.vo: $(V)/StackPut.vo
$(V)/BasicControl.vo: $(V)/StackPut.vo
$(V)/ObjectPort.vo: $(V)/StackPut.vo
$(V)/VariableClock.vo: $(V)/ObjectPort.vo $(V)/BasicControl.vo
$(V)/Variables.vo: $(V)/VariableClock.vo
.PHONY: variables-report variables-audit
variables-report: $(V)/Variables.vo $(V)/Constants.vo $(V)/VariablesAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/VariablesAudit.v >$(B)/variables-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/variables-assumptions.log 18
variables-audit: variables-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.Variables WAFER.Constants >$(B)/variables-replay.log 2>&1 || { tail -20 $(B)/variables-replay.log; exit 1; }
	tail -1 $(B)/variables-replay.log
$(V)/Records.vo: $(V)/ObjectPort.vo
$(V)/BlockStart.vo: $(V)/Records.vo $(V)/BasicControl.vo
$(V)/OpenLabel.vo: $(V)/BlockStart.vo
$(V)/CloseLabel.vo: $(V)/OpenLabel.vo
$(V)/BranchPrefix.vo: $(V)/CloseLabel.vo
$(V)/BranchTable.vo: $(V)/BranchPrefix.vo
$(V)/BranchJump.vo: $(V)/BranchTable.vo
$(V)/MoveTop.vo: $(V)/BranchJump.vo
.PHONY: labels-report labels-audit
labels-report: $(V)/MoveTop.vo $(V)/LabelsAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/LabelsAudit.v >$(B)/labels-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/labels-assumptions.log 18
labels-audit: labels-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.MoveTop >$(B)/labels-replay.log 2>&1 || { tail -20 $(B)/labels-replay.log; exit 1; }
	tail -1 $(B)/labels-replay.log
$(V)/CallPrefix.vo: $(V)/BranchPrefix.vo
$(V)/TableClock.vo: $(V)/CallPrefix.vo
$(V)/Signatures.vo: $(V)/TableClock.vo
$(V)/FrameClock.vo: $(V)/MoveTop.vo $(V)/CallPrefix.vo
$(V)/ClearLocals.vo: $(V)/FrameClock.vo $(V)/Variables.vo
$(V)/NativeCall.vo: $(V)/ClearLocals.vo
$(V)/ReturnClock.vo: $(V)/NativeCall.vo
$(V)/Unwind.vo: $(V)/ReturnClock.vo
$(V)/Launch.vo: $(V)/Unwind.vo
.PHONY: calls-report calls-audit
calls-report: $(V)/Signatures.vo $(V)/Launch.vo $(V)/CallsAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/CallsAudit.v >$(B)/calls-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/calls-assumptions.log 18
calls-audit: calls-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.Signatures WAFER.Launch >$(B)/calls-replay.log 2>&1 || { tail -20 $(B)/calls-replay.log; exit 1; }
	tail -1 $(B)/calls-replay.log
$(V)/PortExtension.vo: $(V)/Launch.vo
$(V)/Mailbox.vo: $(V)/PortExtension.vo
$(V)/HostReply.vo: $(V)/Mailbox.vo
$(V)/HostService.vo: $(V)/HostReply.vo
.PHONY: host-report host-audit
host-report: $(V)/HostService.vo $(V)/HostAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/HostAudit.v >$(B)/host-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/host-assumptions.log 12
host-audit: host-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.HostService >$(B)/host-replay.log 2>&1 || { tail -20 $(B)/host-replay.log; exit 1; }
	tail -1 $(B)/host-replay.log
$(V)/FloatWord.vo: $(V)/WasmWord.vo
$(V)/FloatIssue.vo: $(V)/FloatWord.vo
$(V)/FloatStart.vo: $(V)/FloatIssue.vo
$(V)/FloatSign.vo: $(V)/FloatStart.vo
$(V)/FloatFields.vo: $(V)/FloatSign.vo
$(V)/FloatOrder.vo: $(V)/FloatFields.vo
$(V)/FloatCompare.vo: $(V)/FloatOrder.vo
$(V)/FloatSpecial.vo: $(V)/FloatCompare.vo
$(V)/FloatMin.vo: $(V)/FloatSpecial.vo
.PHONY: float-fast-report float-fast-audit
float-fast-report: $(V)/FloatMin.vo $(V)/FloatFastAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/FloatFastAudit.v >$(B)/float-fast-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/float-fast-assumptions.log 16
float-fast-audit: float-fast-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.FloatMin >$(B)/float-fast-replay.log 2>&1 || { tail -20 $(B)/float-fast-replay.log; exit 1; }
	tail -1 $(B)/float-fast-replay.log
$(V)/Exponent.vo: $(V)/FloatSpecial.vo $(V)/Stages.vo
$(V)/FloatSeed.vo: $(V)/Exponent.vo
$(V)/Truncate.vo: $(V)/FloatSeed.vo
$(V)/IntRange.vo: $(V)/Truncate.vo $(V)/DivPath.vo
$(V)/IntLimit.vo: $(V)/IntRange.vo
$(V)/ToIntClock.vo: $(V)/IntLimit.vo
$(V)/FloatTrunc.vo: $(V)/ToIntClock.vo
.PHONY: trunc-report trunc-audit
trunc-report: $(V)/FloatTrunc.vo $(V)/TruncAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/TruncAudit.v >$(B)/trunc-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/trunc-assumptions.log 14
trunc-audit: trunc-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.FloatTrunc >$(B)/trunc-replay.log 2>&1 || { tail -20 $(B)/trunc-replay.log; exit 1; }
	tail -1 $(B)/trunc-replay.log
$(V)/RoundBits.vo: $(V)/FloatSeed.vo
$(V)/PackClock.vo: $(V)/RoundBits.vo
$(V)/Sticky.vo: $(V)/PackClock.vo
$(V)/Nearest.vo: $(V)/Sticky.vo
$(V)/PackReal.vo: $(V)/Nearest.vo
$(V)/NormalClock.vo: $(V)/PackReal.vo
$(V)/Normalize.vo: $(V)/NormalClock.vo
.PHONY: round-report round-audit
round-report: $(V)/Normalize.vo $(V)/RoundAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/RoundAudit.v >$(B)/round-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/round-assumptions.log 13
round-audit: round-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.Normalize >$(B)/round-replay.log 2>&1 || { tail -20 $(B)/round-replay.log; exit 1; }
	tail -1 $(B)/round-replay.log
$(V)/FloatReal.vo: $(V)/Normalize.vo
$(V)/FromInteger.vo: $(V)/DivSpec.vo $(V)/FloatReal.vo $(V)/IntRange.vo
$(V)/Resize.vo: $(V)/FloatReal.vo
.PHONY: float-convert-report float-convert-audit
float-convert-report: $(V)/FromInteger.vo $(V)/Resize.vo $(V)/FloatConvertAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/FloatConvertAudit.v >$(B)/float-convert-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/float-convert-assumptions.log 12
float-convert-audit: float-convert-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.FromInteger WAFER.Resize >$(B)/float-convert-replay.log 2>&1 || { tail -20 $(B)/float-convert-replay.log; exit 1; }
	tail -1 $(B)/float-convert-replay.log
$(V)/IntegralReal.vo: $(V)/FloatReal.vo
$(V)/IntegralSpec.vo: $(V)/IntegralReal.vo
$(V)/IntegralGrid.vo: $(V)/IntegralReal.vo
$(V)/IntegralClock.vo: $(V)/IntegralGrid.vo
$(V)/IntegralOp.vo: $(V)/IntegralClock.vo $(V)/IntegralSpec.vo
.PHONY: integral-report integral-audit
integral-report: $(V)/IntegralOp.vo $(V)/IntegralAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/IntegralAudit.v >$(B)/integral-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/integral-assumptions.log 13
integral-audit: integral-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.IntegralOp >$(B)/integral-replay.log 2>&1 || { tail -20 $(B)/integral-replay.log; exit 1; }
	tail -1 $(B)/integral-replay.log
$(V)/Unpack.vo: $(V)/FloatReal.vo
$(V)/UnpackPair.vo: $(V)/Unpack.vo
$(V)/Residual.vo: $(V)/FloatReal.vo
$(V)/ProductClock.vo: $(V)/Residual.vo $(V)/UnpackPair.vo
$(V)/Trial.vo: $(V)/Residual.vo $(V)/UnpackPair.vo
$(V)/QuotientClock.vo: $(V)/Trial.vo
$(V)/MulDivSpec.vo: $(V)/FloatReal.vo
$(V)/FloatMulDiv.vo: $(V)/ProductClock.vo $(V)/QuotientClock.vo $(V)/MulDivSpec.vo
.PHONY: float-products-report float-products-audit
float-products-report: $(V)/FloatMulDiv.vo $(V)/FloatProductsAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/FloatProductsAudit.v >$(B)/float-products-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/float-products-assumptions.log 14
float-products-audit: float-products-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.FloatMulDiv >$(B)/float-products-replay.log 2>&1 || { tail -20 $(B)/float-products-replay.log; exit 1; }
	tail -1 $(B)/float-products-replay.log
$(V)/RootBits.vo: $(V)/Trial.vo
$(V)/RootClock.vo: $(V)/RootBits.vo
$(V)/RootStart.vo: $(V)/RootClock.vo
$(V)/FloatRoot.vo: $(V)/RootStart.vo $(V)/MulDivSpec.vo
.PHONY: root-report root-audit
root-report: $(V)/FloatRoot.vo $(V)/RootAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/RootAudit.v >$(B)/root-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/root-assumptions.log 13
root-audit: root-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.FloatRoot >$(B)/root-replay.log 2>&1 || { tail -20 $(B)/root-replay.log; exit 1; }
	tail -1 $(B)/root-replay.log
$(V)/AlignBits.vo: $(V)/FloatReal.vo
$(V)/AlignClock.vo: $(V)/AlignBits.vo
$(V)/AddMagnitude.vo: $(V)/AlignBits.vo
$(V)/AddSpec.vo: $(V)/AddMagnitude.vo $(V)/MulDivSpec.vo
$(V)/AddControl.vo: $(V)/AddSpec.vo
$(V)/FloatAdd.vo: $(V)/AddControl.vo $(V)/AlignClock.vo
.PHONY: float-add-report float-add-audit
float-add-report: $(V)/FloatAdd.vo $(V)/FloatAddAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/FloatAddAudit.v >$(B)/float-add-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/float-add-assumptions.log 11
float-add-audit: float-add-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.FloatAdd >$(B)/float-add-replay.log 2>&1 || { tail -20 $(B)/float-add-replay.log; exit 1; }
	tail -1 $(B)/float-add-replay.log
$(V)/ArithmeticRow.vo: $(V)/FloatTrunc.vo $(V)/FromInteger.vo $(V)/Resize.vo $(V)/IntegralOp.vo $(V)/FloatMulDiv.vo $(V)/FloatRoot.vo $(V)/FloatAdd.vo $(V)/FloatMin.vo $(V)/ShiftClock.vo $(V)/CountClock.vo $(V)/WordConversion.vo
$(V)/ArithmeticTable.vo: $(V)/ArithmeticRow.vo $(V)/Multiply.vo
$(V)/NumericCatalog.vo: $(V)/ArithmeticTable.vo
.PHONY: arithmetic-report arithmetic-audit
arithmetic-report: $(V)/OpcodeTyping.vo $(V)/ArithmeticAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/ArithmeticAudit.v >$(B)/arithmetic-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/arithmetic-assumptions.log 8
arithmetic-audit: arithmetic-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.OpcodeTyping >$(B)/arithmetic-replay.log 2>&1 || { tail -20 $(B)/arithmetic-replay.log; exit 1; }
	tail -1 $(B)/arithmetic-replay.log
$(V)/OpcodeTyping.vo: $(V)/NumericCatalog.vo
$(V)/Flow.vo: $(V)/MemoryStep.vo
$(V)/StackTypes.vo: $(V)/Flow.vo
$(V)/World.vo: $(V)/PageInstruction.vo $(V)/Variables.vo $(V)/StackTypes.vo
$(V)/Effects.vo: $(V)/World.vo
$(V)/Progress.vo: $(V)/Effects.vo
$(V)/Pure.vo: $(V)/Progress.vo $(V)/Constants.vo $(V)/BasicControl.vo $(V)/OpcodeTyping.vo
$(V)/Access.vo: $(V)/Progress.vo
$(V)/LinearOp.vo: $(V)/Progress.vo $(V)/MemoryInstruction.vo
$(V)/Primitive.vo: $(V)/Pure.vo $(V)/Access.vo $(V)/LinearOp.vo
.PHONY: progress-report progress-audit
progress-report: $(V)/Primitive.vo $(V)/ProgressAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/ProgressAudit.v >$(B)/progress-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/progress-assumptions.log 21
progress-audit: progress-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.Primitive >$(B)/progress-replay.log 2>&1 || { tail -20 $(B)/progress-replay.log; exit 1; }
	tail -1 $(B)/progress-replay.log
$(V)/Zones.vo: $(V)/Primitive.vo $(V)/OpenLabel.vo $(V)/BranchTable.vo
$(V)/Display.vo: $(V)/Zones.vo $(V)/MoveTop.vo
$(V)/History.vo: $(V)/Display.vo
$(V)/Enclose.vo: $(V)/Display.vo
$(V)/Focus.vo: $(V)/Enclose.vo $(V)/History.vo
$(V)/Within.vo: $(V)/Focus.vo
$(V)/Delimiter.vo: $(V)/Within.vo
$(V)/Opening.vo: $(V)/Within.vo
$(V)/Jump.vo: $(V)/Within.vo
$(V)/Depth.vo: $(V)/Jump.vo
$(V)/Links.vo: $(V)/Within.vo $(V)/Signatures.vo
$(V)/CallSite.vo: $(V)/Links.vo
$(V)/Activation.vo: $(V)/CallSite.vo $(V)/Opening.vo $(V)/Delimiter.vo $(V)/Depth.vo
.PHONY: activation-report activation-audit
activation-report: $(V)/Activation.vo $(V)/ActivationAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/ActivationAudit.v >$(B)/activation-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/activation-assumptions.log 20
activation-audit: activation-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.Activation >$(B)/activation-replay.log 2>&1 || { tail -20 $(B)/activation-replay.log; exit 1; }
	tail -1 $(B)/activation-replay.log
$(V)/Trail.vo: $(V)/Within.vo $(V)/Unwind.vo $(V)/Launch.vo
$(V)/Procedures.vo: $(V)/Links.vo $(V)/Launch.vo
$(V)/Enter.vo: $(V)/Procedures.vo $(V)/Trail.vo
$(V)/Runtime.vo: $(V)/Enter.vo $(V)/Activation.vo
$(V)/Leave.vo: $(V)/Runtime.vo
$(V)/Invoke.vo: $(V)/Runtime.vo
$(V)/Execution.vo: $(V)/Leave.vo $(V)/Invoke.vo
$(V)/Initial.vo: $(V)/Execution.vo
.PHONY: execution-report execution-audit
execution-report: $(V)/Initial.vo $(V)/ExecutionAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/ExecutionAudit.v >$(B)/execution-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/execution-assumptions.log 11
execution-audit: execution-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.Initial >$(B)/execution-replay.log 2>&1 || { tail -20 $(B)/execution-replay.log; exit 1; }
	tail -1 $(B)/execution-replay.log
$(V)/Frontier.vo: $(V)/Path.vo
$(V)/Reductions.vo: $(V)/Flow.vo
$(V)/Journey.vo: $(V)/Initial.vo $(V)/Frontier.vo $(V)/Reductions.vo
$(V)/Transport.vo: $(V)/PortExtension.vo
$(V)/Driver.vo: $(V)/Journey.vo $(V)/Transport.vo
$(V)/Fragments.vo: $(V)/Frontier.vo
$(V)/Behavior.vo: $(V)/Driver.vo $(V)/Fragments.vo $(V)/GateDialogue.vo
.PHONY: behavior-report behavior-audit
behavior-report: $(V)/Behavior.vo $(V)/BehaviorAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/BehaviorAudit.v >$(B)/behavior-assumptions.log
	python3 formal/scripts/assumptions.py formal/behavior-assumptions.txt $(B)/behavior-assumptions.log 16
behavior-audit: behavior-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.Behavior >$(B)/behavior-replay.log 2>&1 || { tail -20 $(B)/behavior-replay.log; exit 1; }
	tail -1 $(B)/behavior-replay.log
$(V)/Callback.vo: $(V)/Behavior.vo $(V)/HostService.vo
$(V)/ReplyState.vo: $(V)/Callback.vo
$(V)/ReplyPath.vo: $(V)/ReplyState.vo
$(V)/External.vo: $(V)/ReplyPath.vo
$(V)/SiliconExecution.vo: $(V)/External.vo $(V)/Silicon.vo
.PHONY: endpoint-report endpoint-audit
endpoint-report: $(V)/SiliconExecution.vo $(V)/SiliconExecutionAudit.v
	cmp "$(PNL)" $(EQ)/input.pnl.v
	cmp "$(GDS)" $(GEO)/chip.gds
	coqc $(FLAGS) $(LOAD) $(V)/SiliconExecutionAudit.v >$(B)/endpoint-assumptions.log
	python3 formal/scripts/assumptions.py formal/release/assumptions.txt $(B)/endpoint-assumptions.log 10
endpoint-audit: endpoint-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.SiliconExecution >$(B)/endpoint-replay.log 2>&1 || { tail -20 $(B)/endpoint-replay.log; exit 1; }
	tail -1 $(B)/endpoint-replay.log
$(V)/Consumption.vo: $(V)/Prefix.vo
$(V)/FlatCode.vo: $(V)/Zones.vo $(V)/Consumption.vo
$(V)/Blocks.vo: $(V)/FlatCode.vo
$(V)/Expression.vo: $(V)/Blocks.vo
$(V)/LebGrammar.vo: $(V)/Consumption.vo
$(V)/Utf8.vo: $(V)/Consumption.vo
$(V)/Declarations.vo: $(V)/Expression.vo $(V)/Utf8.vo $(V)/LebGrammar.vo
$(V)/Sections.vo: $(V)/Declarations.vo
$(V)/Binary.vo: $(V)/Sections.vo
$(V)/BinaryCases.vo: $(V)/Binary.vo $(V)/FullAdd.vo $(V)/BootImage.vo
.PHONY: binary-report binary-audit
binary-report: $(V)/BinaryCases.vo $(V)/BinaryAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/BinaryAudit.v >$(B)/binary-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/binary-assumptions.log 28
binary-audit: binary-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.BinaryCases >$(B)/binary-replay.log 2>&1 || { tail -20 $(B)/binary-replay.log; exit 1; }
	tail -1 $(B)/binary-replay.log
$(V)/ModuleTypes.vo: $(V)/Binary.vo $(WC)
$(V)/Mvp.vo: $(V)/ModuleTypes.vo
$(V)/Catalog.vo: $(V)/Mvp.vo
$(V)/Allocation.vo: $(V)/Catalog.vo
$(V)/Initializer.vo: $(V)/Allocation.vo $(V)/Flow.vo
$(V)/Instantiate.vo: $(V)/Initializer.vo
$(V)/Install.vo: $(V)/Instantiate.vo
$(V)/InstallCases.vo: $(V)/Install.vo $(V)/BinaryCases.vo
.PHONY: install-report install-audit
install-report: $(V)/InstallCases.vo $(V)/InstallAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/InstallAudit.v >$(B)/install-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/install-assumptions.log 22
install-audit: install-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.InstallCases >$(B)/install-replay.log 2>&1 || { tail -20 $(B)/install-replay.log; exit 1; }
	tail -1 $(B)/install-replay.log
$(V)/TypeKeys.vo: $(V)/Initial.vo $(V)/Binary.vo
$(V)/Rows.vo: $(V)/TypeKeys.vo
$(V)/PatchList.vo: $(V)/Rows.vo $(V)/Install.vo
$(V)/Segments.vo: $(V)/PatchList.vo
$(V)/StoreShape.vo: $(V)/Segments.vo
$(V)/Materialize.vo: $(V)/StoreShape.vo
$(V)/Descriptors.vo: $(V)/Materialize.vo
$(V)/Deploy.vo: $(V)/Descriptors.vo
$(V)/Exports.vo: $(V)/Deploy.vo
$(V)/ClosedSource.vo: $(V)/Exports.vo $(V)/BinaryCases.vo
$(V)/BootSource.vo: $(V)/ClosedSource.vo $(V)/BootInstance.vo
$(V)/BootMemory.vo: $(V)/BootSource.vo
$(V)/BootLaunch.vo: $(V)/BootMemory.vo
$(V)/Examples.vo: $(V)/ClosedSource.vo
.PHONY: deploy-report deploy-audit
deploy-report: $(V)/BootLaunch.vo $(V)/Examples.vo $(V)/DeployAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/DeployAudit.v >$(B)/deploy-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/deploy-assumptions.log 25
deploy-audit: deploy-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.BootLaunch WAFER.Examples >$(B)/deploy-replay.log 2>&1 || { tail -20 $(B)/deploy-replay.log; exit 1; }
	tail -1 $(B)/deploy-replay.log
$(V)/SiliconSource.vo: $(V)/SiliconExecution.vo $(V)/BootLaunch.vo $(V)/Examples.vo
.PHONY: source-report source-audit
source-report: $(V)/SiliconSource.vo $(V)/SiliconSourceAudit.v
	cmp "$(PNL)" $(EQ)/input.pnl.v
	cmp "$(GDS)" $(GEO)/chip.gds
	coqc $(FLAGS) $(LOAD) $(V)/SiliconSourceAudit.v >$(B)/source-assumptions.log
	python3 formal/scripts/assumptions.py formal/release/assumptions.txt $(B)/source-assumptions.log 5
source-audit: source-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.SiliconSource >$(B)/source-replay.log 2>&1 || { tail -20 $(B)/source-replay.log; exit 1; }
	tail -1 $(B)/source-replay.log
$(V)/Claims.vo: $(V)/Install.vo $(V)/Segments.vo
$(V)/Compact.vo: $(V)/Claims.vo
$(V)/Journal.vo: $(V)/Compact.vo $(V)/TypeKeys.vo
$(V)/CatalogBytes.vo: $(V)/Journal.vo
$(V)/Receipt.vo: $(V)/CatalogBytes.vo
$(V)/CaptureLog.vo: $(V)/Receipt.vo
$(B)/monitor.ml: formal/checker/ExportReceipt.v $(V)/CaptureLog.vo
	cp $< $(B)/ExportReceipt.v
	cd $(B) && coqc $(FLAGS) -R deps/koika/coq Koika -R deps/wasm/theories Wasm -Q WAFER WAFER ExportReceipt.v
$(B)/certify: formal/checker/certify.ml $(B)/monitor.ml
	cp $< $(B)/
	cd $(B) && ocamlfind ocamlopt -rectypes -package zarith -linkpkg -w -3 -o certify monitor.mli monitor.ml certify.ml
.PHONY: certify
certify: $(B)/certify
.PHONY: receipt-report receipt-audit
receipt-report: $(V)/CaptureLog.vo $(V)/ReceiptAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/ReceiptAudit.v >$(B)/receipt-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/receipt-assumptions.log 18
receipt-audit: receipt-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.CaptureLog >$(B)/receipt-replay.log 2>&1 || { tail -20 $(B)/receipt-replay.log; exit 1; }
	tail -1 $(B)/receipt-replay.log
$(V)/Publication.vo: $(V)/CaptureLog.vo $(V)/BootLaunch.vo $(V)/Behavior.vo
$(V)/Restriction.vo: $(V)/Behavior.vo $(V)/PortExtension.vo
$(V)/Protection.vo: $(V)/Restriction.vo
$(V)/GateBoot.vo: $(V)/Publication.vo $(V)/Protection.vo $(V)/SiliconSource.vo
.PHONY: handover-report handover-audit
handover-report: $(V)/GateBoot.vo $(V)/GateBootAudit.v
	cmp "$(PNL)" $(EQ)/input.pnl.v
	cmp "$(GDS)" $(GEO)/chip.gds
	coqc $(FLAGS) $(LOAD) $(V)/GateBootAudit.v >$(B)/handover-assumptions.log
	python3 formal/scripts/assumptions.py formal/release/assumptions.txt $(B)/handover-assumptions.log 18
handover-audit: handover-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.GateBoot >$(B)/handover-replay.log 2>&1 || { tail -20 $(B)/handover-replay.log; exit 1; }
	tail -1 $(B)/handover-replay.log
$(V)/Rearm.vo: $(V)/Deploy.vo
$(V)/BoundedPort.vo: $(V)/External.vo
$(V)/Invocation.vo: $(V)/Rearm.vo $(V)/BoundedPort.vo $(V)/GateBoot.vo
$(V)/Session.vo: $(V)/Invocation.vo $(V)/Handoff.vo
$(V)/System.vo: $(V)/Session.vo
.PHONY: system-report system-audit
system-report: $(V)/System.vo $(V)/SystemAudit.v
	cmp "$(PNL)" $(EQ)/input.pnl.v
	cmp "$(GDS)" $(GEO)/chip.gds
	coqc $(FLAGS) $(LOAD) $(V)/SystemAudit.v >$(B)/system-assumptions.log
	python3 formal/scripts/assumptions.py formal/release/assumptions.txt $(B)/system-assumptions.log 17
system-audit: system-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.System >$(B)/system-replay.log 2>&1 || { tail -20 $(B)/system-replay.log; exit 1; }
	tail -1 $(B)/system-replay.log
$(V)/GuardShift.vo: $(V)/Protection.vo
$(V)/GuardPort.vo: $(V)/GuardShift.vo
$(V)/PacketState.vo: $(V)/GuardPort.vo
$(V)/Serializer.vo: $(V)/PacketState.vo
$(V)/FailStop.vo: $(V)/Protection.vo
$(V)/GuardTrace.vo: $(V)/Serializer.vo $(V)/FailStop.vo
$(V)/GuardSystem.vo: $(V)/GuardTrace.vo $(V)/System.vo
.PHONY: serializer-report serializer-audit
serializer-report: $(V)/GuardSystem.vo $(V)/GuardSystemAudit.v
	cmp "$(PNL)" $(EQ)/input.pnl.v
	cmp "$(GDS)" $(GEO)/chip.gds
	coqc $(FLAGS) $(LOAD) $(V)/GuardSystemAudit.v >$(B)/serializer-assumptions.log
	python3 formal/scripts/assumptions.py formal/release/assumptions.txt $(B)/serializer-assumptions.log 22
serializer-audit: serializer-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.GuardSystem >$(B)/serializer-replay.log 2>&1 || { tail -20 $(B)/serializer-replay.log; exit 1; }
	tail -1 $(B)/serializer-replay.log
$(V)/BitNet.vo: $(V)/Cut.vo $(V)/Words.vo
$(V)/GuardLogic.vo: $(V)/BitNet.vo $(V)/GuardPort.vo $(V)/GuardBits.vo
$(B)/guardReference.ml: formal/guard/ExtractGuard.v $(V)/GuardLogic.vo
	cp $< $(B)/
	cd $(B) && coqc $(FLAGS) -R deps/koika/coq Koika -R deps/wasm/theories Wasm -Q WAFER WAFER ExtractGuard.v
$(V)/GuardMode.vo: $(V)/GuardLogic.vo $(V)/Handoff.vo
$(B)/guardNodes: $(B)/guardReference.ml formal/guard/guardNodes.ml
	cp formal/guard/guardNodes.ml $(B)/
	cd $(B) && ocamlfind ocamlopt -package zarith -linkpkg -w -3 -o guardNodes guardReference.mli guardReference.ml guardNodes.ml
$(B)/guard.aig: $(B)/guardNodes
	$< >$@
GU := $(B)/guard
$(GU)/yosys.aag: fpga/wafer_guard.v fpga/guard_table.vh formal/guard/guard.ys | $(V)
	mkdir -p $(GU)
	yosys -ql $(GU)/convert.log formal/guard/guard.ys
$(V)/GuardData.v: $(GU)/yosys.aag $(B)/guard.aig $(B)/sweep formal/guard/propose.py $(wildcard formal/gates/*.py) formal/guard/guard.aag
	python3 formal/guard/propose.py
	cmp formal/guard/guard.aag $(GU)/guard.aag
	cp $(GU)/GuardData.v $@
$(V)/GuardData.vo: $(PLUG)/wafer_data.cmxs
$(V)/GuardWords.vo: $(V)/GuardMode.vo
$(V)/GuardNext.vo: $(V)/GuardWords.vo
$(V)/Aiger.vo: $(V)/Cut.vo
$(V)/GuardFile.vo: $(V)/Aiger.vo $(V)/GuardData.vo $(V)/Format.vo
$(V)/GuardCheck.vo: $(V)/GuardFile.vo $(V)/GuardNext.vo $(V)/Compare.vo
$(V)/GuardRange.vo: $(V)/GuardCheck.vo
$(V)/GuardRun.vo: $(V)/GuardRange.vo
$(V)/GuardBus.vo: $(V)/GuardRun.vo
$(V)/GuardPhase.vo: $(V)/GuardBus.vo
$(V)/GuardStore.vo: $(V)/GuardPhase.vo $(V)/GuardTrace.vo
$(V)/GuardLink.vo: $(V)/GuardStore.vo
$(V)/GuardFabric.vo: $(V)/GuardLink.vo
$(V)/GuardEvents.vo: $(V)/GuardFabric.vo
$(V)/GuardEnd.vo: $(V)/GuardEvents.vo $(V)/GuardSystem.vo
$(V)/GuardSession.vo: $(V)/GuardEnd.vo
.PHONY: fpga-report fpga-audit
fpga-report: guard-table $(V)/GuardFaults.vo $(V)/GuardSession.vo $(V)/GuardSessionAudit.v
	cmp "$(PNL)" $(EQ)/input.pnl.v
	cmp "$(GDS)" $(GEO)/chip.gds
	cmp formal/guard/guard.aag $(GU)/guard.aag
	coqc $(FLAGS) $(LOAD) $(V)/GuardSessionAudit.v >$(B)/fpga-assumptions.log
	python3 formal/scripts/assumptions.py formal/release/assumptions.txt $(B)/fpga-assumptions.log 34
fpga-audit: fpga-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.GuardSession WAFER.GuardFaults >$(B)/fpga-replay.log 2>&1 || { tail -20 $(B)/fpga-replay.log; exit 1; }
	tail -1 $(B)/fpga-replay.log
$(V)/GuardFaults.vo: $(V)/GuardCheck.vo
$(V)/Batch.vo: $(V)/Mirror.vo
$(V)/BatchLogic.v: $(V)/Logic.v | $(V)
	sed -e 's/Require Export Mirror\./Require Export Batch./' \
	  -e 's/^Import ListNotations Mirror\./Import ListNotations Mirror Batch./' \
	  -e 's/Logic\.$$/BatchLogic./' -e 's/mirror_scope/batch_scope/g' \
	  -e 's/Mirror.reset/Batch.reset/g' $< >$@
$(V)/BatchLogic.vo: $(V)/Batch.vo
$(V)/BatchClock.vo: $(V)/BatchLogic.vo $(V)/PhysicalState.vo
$(V)/BatchRun.vo: $(V)/BatchClock.vo $(V)/Closed.vo
$(V)/BootSparse.vo: $(V)/BootLaunch.vo
$(V)/BootSeed.vo: $(V)/BootSparse.vo $(V)/BatchRun.vo $(V)/Protection.vo
$(V)/BootReplay.vo: $(V)/BootSeed.vo $(V)/Publication.vo $(V)/InstallCases.vo
$(V)/BootCases.vo: $(V)/BootReplay.vo
$(V)/BootAddition.vo: $(V)/BootCases.vo
$(V)/BootMalformed.vo: $(V)/BootCases.vo
$(V)/BootValidation.vo: $(V)/BootCases.vo
$(V)/BootLinkage.vo: $(V)/BootCases.vo
$(V)/BootSegments.vo: $(V)/BootCases.vo
$(V)/BootEncoding.vo: $(V)/BootCases.vo
$(V)/BootStart.vo: $(V)/BootCases.vo
$(V)/BootTrap.vo: $(V)/BootCases.vo
$(V)/Correspondence.vo: $(V)/Closed.vo
$(V)/Footprint.vo: $(V)/Correspondence.vo $(V)/Protection.vo
$(V)/BootVariation.vo: $(V)/BootCases.vo $(V)/Footprint.vo
$(V)/OpaquePayload.vo: $(V)/BootVariation.vo
$(V)/PayloadCheck.vo: $(V)/OpaquePayload.vo
$(V)/PayloadMemory.vo: $(V)/OpaquePayload.vo
.PHONY: producer-report producer-audit
producer-report: $(V)/BootAddition.vo $(V)/BootMalformed.vo $(V)/BootValidation.vo $(V)/BootLinkage.vo $(V)/BootSegments.vo $(V)/BootEncoding.vo $(V)/BootStart.vo $(V)/BootTrap.vo $(V)/PayloadCheck.vo $(V)/PayloadMemory.vo $(V)/ProducerAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/ProducerAudit.v >$(B)/producer-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/producer-assumptions.log 31
producer-audit: producer-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.BootAddition WAFER.BootMalformed WAFER.BootValidation WAFER.BootLinkage WAFER.BootSegments WAFER.BootEncoding WAFER.BootStart WAFER.BootTrap WAFER.PayloadCheck WAFER.PayloadMemory >$(B)/producer-replay.log 2>&1 || { tail -20 $(B)/producer-replay.log; exit 1; }
	tail -1 $(B)/producer-replay.log
$(V)/Bench.vo: $(V)/GuardSession.vo $(V)/BootReplay.vo
$(V)/BenchBoot.vo: $(V)/Bench.vo
$(V)/BenchCalls.vo: $(V)/BenchBoot.vo
$(V)/BenchDemo.vo: $(V)/BenchCalls.vo
$(V)/BootPaths.vo: $(V)/BenchDemo.vo $(V)/BootAddition.vo $(V)/BootMalformed.vo $(V)/BootValidation.vo $(V)/BootLinkage.vo $(V)/BootSegments.vo $(V)/BootEncoding.vo $(V)/BootStart.vo $(V)/BootTrap.vo $(V)/PayloadCheck.vo $(V)/PayloadMemory.vo
$(V)/BootCounter.vo: $(V)/BootReplay.vo
$(V)/BenchMeaning.vo: $(V)/BenchDemo.vo
$(V)/BenchAdd.vo: $(V)/BenchMeaning.vo $(V)/BootPaths.vo
$(V)/BenchCounter.vo: $(V)/BenchMeaning.vo $(V)/BootCounter.vo
.PHONY: continuous-report continuous-audit
continuous-report: $(V)/BenchAdd.vo $(V)/BenchCounter.vo $(V)/ContinuousAudit.v
	cmp "$(PNL)" $(EQ)/input.pnl.v
	cmp "$(GDS)" $(GEO)/chip.gds
	coqc $(FLAGS) $(LOAD) $(V)/ContinuousAudit.v >$(B)/continuous-assumptions.log
	python3 formal/scripts/assumptions.py formal/release/assumptions.txt $(B)/continuous-assumptions.log 28
continuous-audit: continuous-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.BenchAdd WAFER.BenchCounter >$(B)/continuous-replay.log 2>&1 || { tail -20 $(B)/continuous-replay.log; exit 1; }
	tail -1 $(B)/continuous-replay.log
$(V)/Window.vo: $(V)/Bench.vo
$(V)/Watchdog.vo: $(V)/Window.vo $(V)/BenchCalls.vo
$(V)/Deadline.vo: $(V)/Watchdog.vo $(V)/BootEncoding.vo
.PHONY: watchdog-report watchdog-audit
watchdog-report: $(V)/Deadline.vo $(V)/WindowAudit.v
	cmp "$(PNL)" $(EQ)/input.pnl.v
	cmp "$(GDS)" $(GEO)/chip.gds
	coqc $(FLAGS) $(LOAD) $(V)/WindowAudit.v >$(B)/watchdog-assumptions.log
	python3 formal/scripts/assumptions.py formal/release/assumptions.txt $(B)/watchdog-assumptions.log 21
watchdog-audit: watchdog-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.Deadline >$(B)/watchdog-replay.log 2>&1 || { tail -20 $(B)/watchdog-replay.log; exit 1; }
	tail -1 $(B)/watchdog-replay.log
$(V)/IndexRam.vo: $(V)/Snapshot.vo
$(V)/RamPort.vo: $(V)/IndexRam.vo
$(V)/RamLink.vo: $(V)/GuardLink.vo $(V)/RamPort.vo
$(V)/RamRead.vo: $(V)/RamPort.vo $(V)/CaptureLog.vo
$(V)/BootRam.vo: $(V)/RamRead.vo $(V)/BootSeed.vo
$(V)/RamRig.vo: $(V)/RamLink.vo $(V)/BootRam.vo $(V)/Deadline.vo
$(V)/SparseBank.vo: $(V)/IndexRam.vo $(V)/Rows.vo $(V)/PatchList.vo
$(V)/SparseSegments.vo: $(V)/Materialize.vo $(V)/SparseBank.vo
$(V)/SparseGuest.vo: $(V)/SparseSegments.vo $(V)/ClosedSource.vo
$(V)/RamGuest.vo: $(V)/SparseGuest.vo $(V)/RamPort.vo $(V)/Session.vo
$(V)/Entry.vo: $(V)/RamGuest.vo $(V)/RamRead.vo
$(V)/Station.vo: $(V)/Entry.vo $(V)/BootRam.vo $(V)/RamLink.vo

# Extract the checked record store and command interface. The Verilator
# wrapper below supplies only top-level handshakes and input arguments.
$(B)/runtime.ml: formal/station/ExportStation.v $(V)/Runner.vo
	cp $< $(B)/ExportStation.v
	cd $(B) && coqc $(FLAGS) -R deps/koika/coq Koika -R deps/wasm/theories Wasm -Q WAFER WAFER ExportStation.v

$(B)/runtime.cmx: $(B)/runtime.ml
	! grep -n 'AXIOM TO BE REALIZED' $< $(B)/runtime.mli
	ulimit -s 262144 && cd $(B) && ocamlfind ocamlopt -rectypes -package zarith -w -3 -c runtime.mli runtime.ml

$(B)/wafer-run: $(B)/runtime.cmx formal/station/bridge.c formal/station/wafer_run.ml formal/station/driver.ml build/guard/guard.so
	cp formal/station/{bridge.c,driver.ml,wafer_run.ml} $(B)/
	cd $(B) && ocamlopt -ccopt -Wall -ccopt -Wextra -c bridge.c
	cd $(B) && ocamlfind ocamlopt -rectypes -package zarith -linkpkg -o wafer-run \
	  runtime.cmx driver.ml wafer_run.ml bridge.o ../guard/guard.o ../guard/Vguard_top__ALL.a \
	  ../guard/verilated.o ../guard/verilated_threads.o -cclib -lstdc++ -cclib -latomic -cclib -lpthread

.PHONY: station
station: $(B)/wafer-run
$(V)/RamTurns.vo: $(V)/Station.vo $(V)/BenchMeaning.vo $(V)/Window.vo
$(V)/GlobalRead.vo: $(V)/Station.vo
$(V)/StationEnd.vo: $(V)/RamTurns.vo $(V)/RamRig.vo $(V)/GlobalRead.vo
$(V)/StationWire.vo: $(V)/StationEnd.vo
$(V)/StationDemo.vo: $(V)/StationWire.vo $(V)/BenchAdd.vo $(V)/BenchCounter.vo
.PHONY: station-report station-audit
station-report: $(V)/StationDemo.vo $(V)/StationAudit.v
	cmp "$(PNL)" $(EQ)/input.pnl.v
	cmp "$(GDS)" $(GEO)/chip.gds
	coqc $(FLAGS) $(LOAD) $(V)/StationAudit.v >$(B)/station-assumptions.log
	python3 formal/scripts/assumptions.py formal/release/assumptions.txt $(B)/station-assumptions.log 40
station-audit: station-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.StationDemo >$(B)/station-replay.log 2>&1 || { tail -20 $(B)/station-replay.log; exit 1; }
	tail -1 $(B)/station-replay.log
$(V)/Burst.vo: $(V)/Machine.vo $(V)/BatchClock.vo $(V)/RamPort.vo $(V)/Protection.vo
$(V)/BurstBoot.vo: $(V)/Burst.vo $(V)/BootRam.vo $(V)/BootReplay.vo
$(V)/BankArray.vo: $(V)/BatchClock.vo $(V)/BusStep.vo
$(V)/Quick.vo: $(V)/BankArray.vo
$(V)/QuickLogic.v: $(V)/Logic.v | $(V)
	sed -e 's/Require Export Mirror\./Require Export Quick./' \
	  -e 's/^Import ListNotations Mirror\./Import ListNotations Mirror Quick./' \
	  -e 's/Logic\.$$/QuickLogic./' -e 's/mirror_scope/quick_scope/g' \
	  -e 's/Mirror.reset/Quick.reset/g' $< >$@
$(V)/QuickLogic.vo: $(V)/Quick.vo
$(V)/QuickClock.vo: $(V)/QuickLogic.vo $(V)/Burst.vo
$(V)/Rapid.vo: $(V)/QuickClock.vo
$(V)/RapidBoot.vo: $(V)/Rapid.vo $(V)/BurstBoot.vo
$(V)/RapidCalls.vo: $(V)/RapidBoot.vo $(V)/StationWire.vo
.PHONY: rapid-report rapid-audit
rapid-report: $(V)/RapidReject.vo $(V)/RapidEdges.vo $(V)/Spin.vo $(V)/RapidAudit.v
	cmp "$(PNL)" $(EQ)/input.pnl.v
	cmp "$(GDS)" $(GEO)/chip.gds
	coqc $(FLAGS) $(LOAD) $(V)/RapidAudit.v >$(B)/rapid-assumptions.log
	python3 formal/scripts/assumptions.py formal/corpus/assumptions.txt $(B)/rapid-assumptions.log 47
rapid-audit: rapid-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.RapidReject WAFER.RapidEdges WAFER.Spin >$(B)/rapid-replay.log 2>&1 || { tail -20 $(B)/rapid-replay.log; exit 1; }
	tail -1 $(B)/rapid-replay.log
$(V)/RapidEdges.vo: $(V)/RapidCalls.vo

.PHONY: attest host-attest
export CERT_INPUT CERT_CALLS CERT_COUNT CERT_CATALOG
host-attest: $(V)/TagCases.vo $(B)/wafer-run
attest: $(V)/RapidCalls.vo
attest host-attest: $(V)/RapidReject.vo $(PLUG)/wafer_data.cmxs
	cmp "$(PNL)" $(EQ)/input.pnl.v
	cmp "$(GDS)" $(GEO)/chip.gds
	PYTHONPATH=tools:test python3 formal/corpus/$(if $(filter host-attest,$@),hosted,attest).py
	coqc -noglob $(FLAGS) $(LOAD) -Q build/certificate Attest build/certificate/LocalProof.v
	coqchk -bytecode-compiler yes $(LOAD) -Q build/certificate Attest Attest.LocalProof >build/certificate/replay.log 2>&1 || { tail -20 build/certificate/replay.log; exit 1; }
	tail -1 build/certificate/replay.log
$(V)/RapidReject.vo: $(V)/RapidBoot.vo

.PHONY: corpus
corpus: $(V)/RapidCalls.vo $(V)/RapidReject.vo $(V)/TagBatch.vo $(PLUG)/wafer_data.cmxs
	cmp "$(PNL)" $(EQ)/input.pnl.v
	cmp "$(GDS)" $(GEO)/chip.gds
	test -d "$(CORE)"
	PYTHONPATH=tools:test python3 formal/corpus/suite.py "$(CORE)"
	PYTHONPATH=tools:test python3 formal/corpus/host_suite.py "$(CORE)"
	python3 formal/corpus/prove.py --hosted --jobs $(JOBS)
$(V)/RepeatPath.vo: $(V)/Burst.vo $(V)/Frontier.vo
$(V)/LoopEntry.vo: $(V)/RapidCalls.vo
$(V)/Spin.vo: $(V)/LoopEntry.vo $(V)/RepeatPath.vo
$(V)/EchoHost.vo: $(WC)
$(V)/EchoWords.vo: $(V)/EchoHost.vo $(V)/RamPort.vo $(V)/Linear.vo
$(V)/EchoRam.vo: $(V)/EchoWords.vo $(V)/Mailbox.vo
$(V)/EchoReply.vo: $(V)/EchoRam.vo $(V)/HostService.vo $(V)/StackTypes.vo
$(V)/HostPool.vo: $(V)/EchoHost.vo
$(V)/HostCatalog.vo: $(V)/HostPool.vo $(V)/Claims.vo
$(V)/EchoTyped.vo: $(V)/EchoReply.vo $(V)/Procedures.vo
$(V)/HostSpace.vo: $(V)/HostPool.vo $(V)/Allocation.vo
$(V)/HostFit.vo: $(V)/HostSpace.vo $(V)/Deploy.vo
$(V)/EchoContract.vo: $(V)/EchoTyped.vo $(V)/BoundedPort.vo $(V)/CatalogBytes.vo
$(V)/HostLink.vo: $(V)/HostCatalog.vo $(V)/Receipt.vo
$(V)/HostPatch.vo: $(V)/SparseSegments.vo $(V)/HostFit.vo $(V)/HostLink.vo
$(V)/HostImage.vo: $(V)/HostPatch.vo
$(V)/HostModule.vo: $(V)/HostImage.vo $(V)/EchoContract.vo
$(V)/EchoGuest.vo: $(V)/HostModule.vo $(V)/Session.vo
$(V)/EchoBoot.vo: $(V)/HostModule.vo $(V)/BootSeed.vo $(V)/RamRead.vo
$(V)/EchoPort.vo: $(V)/EchoBoot.vo $(V)/EchoGuest.vo $(V)/BootRam.vo $(V)/RamLink.vo
$(V)/EchoChoice.vo: $(V)/EchoGuest.vo $(V)/Entry.vo
$(V)/EchoReady.vo: $(V)/EchoChoice.vo
$(V)/EchoRoot.vo: $(V)/EchoReady.vo $(V)/Burst.vo
$(V)/EchoReturn.vo: $(V)/EchoRoot.vo
$(V)/EchoHistory.vo: $(V)/EchoReturn.vo
$(V)/EchoSchedule.vo: $(V)/EchoHistory.vo $(V)/GuardSession.vo
$(V)/EchoWire.vo: $(V)/EchoSchedule.vo $(V)/BenchCalls.vo $(V)/EchoPort.vo
$(V)/EchoStation.vo: $(V)/EchoPort.vo $(V)/EchoChoice.vo $(V)/GlobalRead.vo
$(V)/Runner.vo: $(V)/EchoStation.vo
$(V)/EchoProof.vo: $(V)/EchoWire.vo $(V)/RapidBoot.vo $(V)/EchoStation.vo
$(V)/EchoCheck.vo: $(V)/EchoProof.vo $(V)/Runner.vo
$(V)/EchoEdges.vo: $(V)/EchoCheck.vo

.PHONY: echo-report echo-audit
echo-report: $(V)/EchoEdges.vo $(V)/EchoAudit.v
	cmp "$(PNL)" $(EQ)/input.pnl.v
	cmp "$(GDS)" $(GEO)/chip.gds
	PYTHONPATH=tools:test:formal/corpus python3 formal/station/fixtures.py
	coqc $(FLAGS) $(LOAD) $(V)/EchoAudit.v >$(B)/echo-assumptions.log
	python3 formal/scripts/assumptions.py formal/corpus/assumptions.txt $(B)/echo-assumptions.log 151
echo-audit: echo-report tag-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.TagCases >$(B)/echo-replay.log 2>&1 || { tail -20 $(B)/echo-replay.log; exit 1; }
	tail -1 $(B)/echo-replay.log
$(V)/Tagged.vo: $(V)/EchoCheck.vo $(V)/StationWire.vo
$(V)/TagCount.vo: $(V)/Tagged.vo
$(V)/TagProof.vo: $(V)/TagCount.vo
$(V)/TagChoice.vo: $(V)/TagProof.vo
$(V)/TagSession.vo: $(V)/TagChoice.vo
$(V)/TagBoot.vo: $(V)/TagSession.vo
$(V)/TagSystem.vo: $(V)/TagBoot.vo
$(V)/TagReject.vo: $(V)/TagBoot.vo
$(V)/TagCases.vo: $(V)/TagSystem.vo $(V)/TagReject.vo $(V)/EchoEdges.vo $(V)/BootCases.vo

.PHONY: tag-report
tag-report: $(V)/TagCases.vo $(V)/TagAudit.v
	cmp "$(PNL)" $(EQ)/input.pnl.v
	cmp "$(GDS)" $(GEO)/chip.gds
	coqc $(FLAGS) $(LOAD) $(V)/TagAudit.v >$(B)/tag-assumptions.log
	python3 formal/scripts/assumptions.py formal/corpus/assumptions.txt $(B)/tag-assumptions.log 44
$(V)/TagBatch.vo: $(V)/TagCases.vo

$(V)/Request.v: formal/compiler/Request.v | $(V)
	cp $< $@
$(V)/Request.vo: $(V)/Receipt.vo

TERMS := $(B)/plugins/wafer_terms
$(TERMS)/wafer_terms.cmxs: formal/compiler/wafer_terms.mlg formal/compiler/META
	mkdir -p $(TERMS)
	cp $^ $(TERMS)/
	cd $(TERMS) && coqpp wafer_terms.mlg && ocamlfind ocamlopt -thread -rectypes -package coq-core.vernac -shared -o wafer_terms.cmxs wafer_terms.ml
$(B)/terms.jsonl: $(TERMS)/wafer_terms.cmxs $(V)/Request.vo formal/compiler/Inspect.v
	cp formal/compiler/Inspect.v $(V)/
	coqc $(FLAGS) $(LOAD) $(V)/Inspect.v
$(V)/Vine.vo: $(V)/Sapling.vo
$(V)/VineFix.vo: $(V)/Vine.vo
$(B)/math.jsonl: $(TERMS)/wafer_terms.cmxs $(V)/TreeMath.vo formal/compiler/MathTerms.v
	cp formal/compiler/MathTerms.v $(V)/
	coqc $(FLAGS) $(LOAD) $(V)/MathTerms.v
$(V)/TreeTypes.vo: $(V)/Vine.vo
$(V)/TreeBinary.vo: $(V)/TreeTypes.vo $(V)/VineFix.vo $(V)/TreeMath.vo
$(V)/TreeIndex.vo: $(V)/TreeBinary.vo
$(V)/TreeSearch.vo: $(V)/Sapling.vo
$(B)/search.jsonl: $(TERMS)/wafer_terms.cmxs $(V)/TreeSearch.vo formal/compiler/SearchTerms.v
	cp formal/compiler/SearchTerms.v $(V)/
	coqc $(FLAGS) $(LOAD) $(V)/SearchTerms.v
$(V)/TreeCompare.vo: $(V)/TreeGeneric.vo $(V)/TreeData.vo
$(V)/TreeFold.vo: $(V)/TreeData.vo
$(B)/combine.jsonl: $(TERMS)/wafer_terms.cmxs $(V)/TreeCombine.vo formal/compiler/CombineTerms.v
	cp formal/compiler/CombineTerms.v $(V)/
	coqc $(FLAGS) $(LOAD) $(V)/CombineTerms.v
$(V)/TreeOrder.vo: $(V)/TreeCombine.vo $(V)/Request.vo
TREE_NAMES := TreeTypes TreeBinary TreeGeneric TreeReader TreeWords TreeData TreeGrammar TreeParse TreeCheck TreeValid TreeEmit
TREE_INPUTS := $(B)/terms.jsonl $(B)/math.jsonl $(B)/search.jsonl $(B)/combine.jsonl
TREE_SOURCE := $(addsuffix .v,$(addprefix $(V)/,$(TREE_NAMES)))
$(TREE_SOURCE) &: formal/compiler/translate.py $(TREE_INPUTS)
	python3 $<
$(V)/TreeGeneric.vo: $(V)/TreeSearch.vo $(V)/TreeIndex.vo
$(V)/TreeReader.vo: $(V)/TreeIndex.vo $(V)/Request.vo
$(V)/TreeWords.vo: $(V)/TreeReader.vo
$(V)/TreeData.vo: $(V)/TreeWords.vo
$(V)/TreeGrammar.vo: $(V)/TreeData.vo
$(V)/TreeParse.vo: $(V)/TreeGrammar.vo $(V)/TreeCompare.vo
$(V)/TreeCheck.vo: $(V)/TreeParse.vo $(V)/TreeFold.vo
$(V)/TreeValid.vo: $(V)/TreeCheck.vo
$(V)/TreeEmit.vo: $(V)/TreeValid.vo $(V)/TreeOrder.vo
$(V)/TreeBoot.vo: $(V)/TreeEmit.vo
$(V)/TreeStore.vo: $(V)/Sapling.vo
$(V)/TreeControl.vo: $(V)/TreeStore.vo
$(B)/treeCode.ml: formal/compiler/ExportTree.v $(V)/TreeBoot.vo
	cp $< $(B)/
	cd $(B) && coqc $(FLAGS) -R deps/koika/coq Koika -R deps/wasm/theories Wasm -Q WAFER WAFER ExportTree.v
$(B)/pack: formal/compiler/pack.ml $(B)/treeCode.ml
	cp $< $(B)/
	ulimit -s 262144 && cd $(B) && ocamlfind ocamlopt -package zarith -linkpkg -rectypes -w -3 -o pack treeCode.mli treeCode.ml pack.ml
$(B)/prepare.rom: $(B)/pack
	$< >$@
$(V)/TreeROM.vo: $(V)/Sapling.vo $(V)/TreeSearch.vo
$(V)/TreeImage.vo: $(V)/TreeImage.v $(V)/TreeROM.vo $(V)/TreeBoot.vo $(V)/TreeControl.vo $(PLUG)/wafer_data.cmxs $(B)/prepare.rom boot/prepare.rom
	cmp $(B)/prepare.rom boot/prepare.rom
	coqc $(FLAGS) $(LOAD) $(V)/TreeImage.v
$(V)/TreeWasm.vo: $(V)/HostModule.vo $(V)/TreeControl.vo
$(V)/TreeBus.vo: $(V)/TreeWasm.vo $(V)/Rapid.vo $(V)/TreePermit.vo
$(V)/TreeCut.vo: $(V)/TreeBus.vo
$(V)/TreePath.vo: $(V)/TreeCut.vo
$(V)/TreePermit.vo: $(V)/Protection.vo

# The two FPGA builds differ at the private global and mailbox permissions.
TG := $(B)/tree
TREE_GUARD := GuardPort PacketState Serializer FailStop GuardTrace GuardLogic GuardMode GuardWords GuardNext GuardFile GuardCheck GuardRange GuardRun GuardBus GuardPhase GuardStore GuardLink GuardFabric GuardEvents
$(addsuffix .v,$(addprefix $(V)/Tree,$(TREE_GUARD))): $(V)/Tree%.v: formal/theories/%.v formal/compiler/guard.py | $(V)
	python3 formal/compiler/guard.py $< $@
$(V)/TreeGuardPort.vo: $(V)/TreePermit.vo $(V)/GuardShift.vo
$(V)/TreePacketState.vo: $(V)/TreeGuardPort.vo
$(V)/TreeSerializer.vo: $(V)/TreePacketState.vo
$(V)/TreeFailStop.vo: $(V)/TreePermit.vo
$(V)/TreeGuardTrace.vo: $(V)/TreeSerializer.vo $(V)/TreeFailStop.vo
$(V)/TreeGuardLogic.vo: $(V)/BitNet.vo $(V)/TreeGuardPort.vo $(V)/GuardBits.vo
$(TG)/guardReference.ml: formal/guard/ExtractGuard.v $(V)/TreeGuardLogic.vo formal/compiler/guard.py
	mkdir -p $(TG)
	python3 formal/compiler/guard.py $< $(TG)/ExtractGuard.v
	cd $(TG) && coqc $(FLAGS) -R ../deps/koika/coq Koika -R ../deps/wasm/theories Wasm -Q ../WAFER WAFER ExtractGuard.v
$(TG)/guard.aig: $(TG)/guardReference.ml formal/guard/guardNodes.ml formal/compiler/guard.py
	python3 formal/compiler/guard.py formal/guard/guardNodes.ml $(TG)/guardNodes.ml
	cd $(TG) && ocamlfind ocamlopt -package zarith -linkpkg -w -3 -o guardNodes guardReference.mli guardReference.ml guardNodes.ml && ./guardNodes >guard.aig
$(TG)/guard/yosys.aag: fpga/wafer_guard.v fpga/guard_table.vh formal/guard/guard.ys
	mkdir -p $(TG)/guard
	sed -e 's|read_verilog |read_verilog -DWAFER_TREE_BOOT |' -e 's|$(GU)/|$(TG)/guard/|' formal/guard/guard.ys >$(TG)/guard.ys
	yosys -ql $(TG)/convert.log $(TG)/guard.ys
$(TG)/guard/GuardData.v: $(TG)/guard/yosys.aag $(TG)/guard.aig $(B)/sweep formal/guard/propose.py $(wildcard formal/gates/*.py)
	cp $(B)/sweep $(TG)/
	python3 formal/guard/propose.py --build $(TG)
$(V)/TreeGuardData.v: $(TG)/guard/GuardData.v formal/guard/tree.aag
	cmp formal/guard/tree.aag $(TG)/guard/guard.aag
	cp $< $@
$(V)/TreeGuardData.vo: $(PLUG)/wafer_data.cmxs
$(V)/TreeGuardMode.vo: $(V)/TreeGuardLogic.vo $(V)/Handoff.vo
$(V)/TreeGuardWords.vo: $(V)/TreeGuardMode.vo
$(V)/TreeGuardNext.vo: $(V)/TreeGuardWords.vo
$(V)/TreeGuardFile.vo: $(V)/Aiger.vo $(V)/TreeGuardData.vo $(V)/Format.vo
$(V)/TreeGuardCheck.vo: $(V)/TreeGuardFile.vo $(V)/TreeGuardNext.vo $(V)/Compare.vo
$(V)/TreeGuardRange.vo: $(V)/TreeGuardCheck.vo
$(V)/TreeGuardRun.vo: $(V)/TreeGuardRange.vo
$(V)/TreeGuardBus.vo: $(V)/TreeGuardRun.vo
$(V)/TreeGuardPhase.vo: $(V)/TreeGuardBus.vo
$(V)/TreeGuardStore.vo: $(V)/TreeGuardPhase.vo $(V)/TreeGuardTrace.vo
$(V)/TreeGuardLink.vo: $(V)/TreeGuardStore.vo
$(V)/TreeGuardFabric.vo: $(V)/TreeGuardLink.vo
$(V)/TreeGuardEvents.vo: $(V)/TreeGuardFabric.vo
$(V)/TreeHost.vo: $(V)/TreeWasm.vo $(V)/TreeSearch.vo
$(V)/TreeSteps.vo: $(V)/TreeHost.vo
$(V)/TreeLoop.vo: $(V)/TreeSteps.vo
$(V)/TreeDelivery.vo: $(V)/TreePath.vo $(V)/TreeLoop.vo $(V)/TreeImage.vo $(V)/SiliconExecution.vo
.PHONY: tree-report tree-audit
tree-report: $(V)/TreeDelivery.vo $(V)/TreeAudit.v
	python3 formal/compiler/check.py
	cmp $(B)/prepare.rom boot/prepare.rom
	cmp "$(PNL)" $(EQ)/input.pnl.v
	cmp "$(GDS)" $(GEO)/chip.gds
	coqc $(FLAGS) $(LOAD) $(V)/TreeAudit.v >$(B)/tree-assumptions.log
	python3 formal/scripts/assumptions.py formal/corpus/assumptions.txt $(B)/tree-assumptions.log 39
tree-audit: tree-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.TreeDelivery >$(B)/tree-replay.log 2>&1 || { tail -20 $(B)/tree-replay.log; exit 1; }
	tail -1 $(B)/tree-replay.log

TREE_SESSION := GuardSystem GuardEnd GuardSession Bench BenchCalls RamLink EchoPort EchoSchedule EchoWire
$(addsuffix .v,$(addprefix $(V)/Tree,$(TREE_SESSION))): $(V)/Tree%.v: formal/theories/%.v formal/compiler/guard.py formal/compiler/session.py | $(V)
	python3 formal/compiler/session.py $< $@
$(V)/TreeGuardSystem.vo: $(V)/TreeGuardTrace.vo $(V)/System.vo
$(V)/TreeGuardEnd.vo: $(V)/TreeGuardEvents.vo $(V)/TreeGuardSystem.vo
$(V)/TreeGuardSession.vo: $(V)/TreeGuardEnd.vo
$(V)/TreeBench.vo: $(V)/TreeGuardSession.vo
$(V)/TreeBenchCalls.vo: $(V)/TreeBench.vo
$(V)/TreeRamLink.vo: $(V)/TreeGuardLink.vo $(V)/RamPort.vo
$(V)/TreeEchoPort.vo: $(V)/EchoGuest.vo $(V)/TreeRamLink.vo
$(V)/TreeEchoSchedule.vo: $(V)/EchoHistory.vo $(V)/TreeGuardSession.vo
$(V)/TreeEchoWire.vo: $(V)/TreeEchoSchedule.vo $(V)/TreeBenchCalls.vo $(V)/TreeEchoPort.vo
$(V)/TreeReset.vo: $(V)/TreeDelivery.vo
$(V)/TreeStage.vo: $(V)/TreeDelivery.vo $(V)/EchoGuest.vo
$(V)/TreeHeap.vo: $(V)/TreeStore.vo
$(V)/TreeArena.vo: $(V)/TreeHeap.vo $(V)/TreeBus.vo
$(V)/TreeSeed.vo: $(V)/TreeHeap.vo $(V)/TreeImage.vo
$(V)/TreeBuild.vo: $(V)/TreeHeap.vo $(V)/TreeTypes.vo
$(V)/TreeInit.vo: $(V)/TreeSeed.vo $(V)/TreeBuild.vo $(V)/TreeArena.vo
$(V)/TreeBudget.vo: $(V)/TreeInit.vo $(V)/TreeDelivery.vo
$(V)/TreeCircuit.vo: $(V)/TreeReset.vo $(V)/TreeStage.vo $(V)/TreeGuardEvents.vo
$(V)/TreeRead.vo: $(V)/TreeArena.vo $(V)/TreeStage.vo
$(V)/TreeBoard.vo: $(V)/TreeRead.vo $(V)/TreeCircuit.vo $(V)/TreeRamLink.vo $(V)/TreeInit.vo
$(V)/TreeRoute.vo: $(V)/TreeReset.vo
$(V)/TreeFault.vo: $(V)/Protection.vo
$(V)/TreeQuota.vo: $(V)/TreeBudget.vo $(V)/TreeFault.vo $(V)/TreeRoute.vo
$(V)/TreeTerminal.vo: $(V)/TreeQuota.vo $(V)/TreeBoard.vo
$(V)/TreeHandoff.vo: $(V)/TreeTerminal.vo $(V)/TreeBench.vo
$(V)/TreeTurns.vo: $(V)/TreeBenchCalls.vo $(V)/TreeEchoPort.vo
$(V)/TreeGuest.vo: $(V)/TreeTurns.vo $(V)/TreeEchoWire.vo $(V)/TagChoice.vo
$(V)/TreeSystem.vo: $(V)/TreeGuest.vo $(V)/TreeHandoff.vo $(V)/TreeEffects.vo
$(V)/HeadShape.vo: $(V)/BusStep.vo $(V)/Peripheral.vo
$(V)/GuestAccess.vo: $(V)/HeadShape.vo $(V)/Protection.vo $(V)/BoundedPort.vo
$(V)/GuestImage.vo: $(V)/GuestAccess.vo $(V)/EchoReady.vo
$(V)/GuestService.vo: $(V)/GuestImage.vo $(V)/EchoRoot.vo
$(V)/GuestEffects.vo: $(V)/GuestService.vo $(V)/EchoHistory.vo
$(V)/TreeEffects.vo: $(V)/GuestReplay.vo $(V)/TreeEchoSchedule.vo $(V)/EchoCheck.vo
$(V)/GuestProgress.vo: $(V)/GuestService.vo $(V)/EchoReturn.vo
$(V)/TreeOpen.vo: $(V)/GuestProgress.vo $(V)/TreeEchoWire.vo
$(V)/TreePending.vo: $(V)/TreeOpen.vo $(V)/TreeSystem.vo
$(V)/TreePeak.vo: $(V)/TreeTerminal.vo
$(V)/TreeProfile.vo: $(V)/TreePeak.vo $(V)/TreeSystem.vo
$(V)/GuestReplay.vo: $(V)/GuestEffects.vo $(V)/TreeEchoWire.vo
$(V)/EndToEnd.vo: $(V)/TreePending.vo $(V)/TreeProfile.vo

.PHONY: tree-system-report tree-system-audit
tree-system-report: $(V)/EndToEnd.vo $(V)/TreeSystemAudit.v
	cmp formal/guard/tree.aag $(TG)/guard/guard.aag
	coqc $(FLAGS) $(LOAD) $(V)/TreeSystemAudit.v >$(B)/tree-system-assumptions.log
	python3 formal/scripts/assumptions.py formal/corpus/assumptions.txt $(B)/tree-system-assumptions.log 92
tree-system-audit: tree-report tree-system-report
	coqchk -bytecode-compiler yes $(LOAD) WAFER.EndToEnd >$(B)/tree-system-replay.log 2>&1 || { tail -20 $(B)/tree-system-replay.log; exit 1; }
	tail -1 $(B)/tree-system-replay.log
$(V)/TreeCache.vo: $(V)/TreeHeap.vo $(V)/IndexRam.vo
$(V)/TreeFast.vo: $(V)/TreeCache.vo $(V)/TreeBudget.vo
$(V)/TreeFinish.vo: $(V)/TreeFast.vo $(V)/TreeBoard.vo
$(V)/TreeCompute.vo: $(V)/TreeFinish.vo $(V)/TreeQuota.vo
$(V)/TreeDock.vo: $(V)/TreeCompute.vo $(V)/TreeHandoff.vo $(V)/TreeEchoPort.vo
$(V)/TreeRunner.vo: $(V)/TreeDock.vo $(V)/Runner.vo

TR := $(TG)/runner
$(TR)/runtime.ml: formal/compiler/ExportRunner.v $(V)/TreeRunner.vo
	mkdir -p $(TR)
	cp $< $(TR)/
	ulimit -s 262144 && cd $(TR) && coqc $(FLAGS) -R ../../deps/koika/coq Koika \
	  -R ../../deps/wasm/theories Wasm -Q ../../WAFER WAFER ExportRunner.v
$(TR)/frozen.ml: formal/compiler/freeze.py boot/prepare.rom
	mkdir -p $(TR)
	python3 $^ >$@
$(TR)/runtime.cmx: $(TR)/runtime.ml $(TR)/frozen.ml
	! grep -n 'AXIOM TO BE REALIZED' $< $(TR)/runtime.mli
	ulimit -s 262144 && cd $(TR) && $(GEOOPT) -c frozen.ml runtime.mli runtime.ml
$(B)/wafer-tree: $(TR)/runtime.cmx formal/station/bridge.c formal/station/wafer_run.ml formal/compiler/driver.ml build/tree-guard/guard.so
	cp formal/station/{bridge.c,wafer_run.ml} formal/compiler/driver.ml $(TR)/
	cd $(TR) && ocamlopt -ccopt -Wall -ccopt -Wextra -c bridge.c
	cd $(TR) && $(GEOOPT) -linkpkg -o ../../wafer-tree frozen.cmx runtime.cmx driver.ml wafer_run.ml bridge.o \
	  ../../../tree-guard/guard.o ../../../tree-guard/Vguard_top__ALL.a ../../../tree-guard/verilated.o \
	  ../../../tree-guard/verilated_threads.o -cclib -lstdc++ -cclib -latomic -cclib -lpthread
.PHONY: tree-station
tree-station: $(B)/wafer-tree
$(V)/TreeMeter.vo: $(V)/TreeControl.vo
$(V)/TreeDuration.vo: $(V)/TreeMeter.vo $(V)/TreeProfile.vo $(V)/TreeReserve.vo
$(V)/TreeReserve.vo: $(V)/TreeBudget.vo
$(V)/TreePilot.vo: $(V)/TreeDuration.vo
$(V)/TreeExamples.vo: $(V)/TreePilot.vo $(V)/TagCases.vo $(V)/SampleImage.vo
$(V)/TreeResult.vo: $(V)/TreeRunner.vo $(V)/EndToEnd.vo
$(V)/TreeClient.vo: $(V)/TreeResult.vo
$(V)/TreeClientCalls.vo: $(V)/TreeBenchCalls.vo
$(V)/TreeEnvironment.vo: $(V)/TreeClient.vo $(V)/TreeClientCalls.vo
$(V)/WAFERProof.vo: $(V)/TreeEnvironment.vo
.PHONY: tree-runner-report tree-release-audit tree-release-replay
tree-runner-report: $(V)/WAFERProof.vo $(V)/TreeExamples.vo $(V)/TreeRunnerAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/TreeRunnerAudit.v >$(B)/tree-runner-assumptions.log
	python3 formal/scripts/assumptions.py formal/corpus/assumptions.txt $(B)/tree-runner-assumptions.log 65
tree-release-replay: $(V)/WAFERProof.vo $(V)/TreeExamples.vo
	ulimit -s 262144 && coqchk -bytecode-compiler yes $(LOAD) WAFER.WAFERProof WAFER.TreeExamples >$(B)/tree-release-replay.log 2>&1 || { tail -20 $(B)/tree-release-replay.log; exit 1; }
	for t in WAFERProof.wafer TreeEnvironment.correct TreeExamples.addition TreeExamples.callbacks TreeRunner.sealed Routed.powered_macro; do \
	  grep -Fx "  checking cst:WAFER.$${t%.*}.$$t" $(B)/tree-release-replay.log || exit 1; done
	tail -1 $(B)/tree-release-replay.log
tree-release-audit: tree-report tree-system-report tree-runner-report tree-release-replay
$(V)/SignalOrder.vo: $(V)/Powered.vo
$(V)/CellSamples.vo: $(V)/SignalOrder.vo $(V)/DeviceContracts.vo
$(V)/PlanRows.vo: $(V)/SignalOrder.vo $(V)/PowerModel.vo $(V)/Sequential.vo $(V)/Exact.vo
$(V)/LibraryIndex.vo: $(V)/CellLibrary.vo $(V)/Hierarchy.vo
$(V)/SignalTrace.vo: $(V)/PlanRows.vo $(V)/CellSamples.vo $(V)/Routed.vo
$(V)/PlacedLibrary.vo: $(V)/LibraryIndex.vo
$(V)/WaveCircuit.vo: $(V)/PlacedLibrary.vo $(V)/SignalTrace.vo
$(V)/RouteIndex.vo: $(V)/PlanRows.vo $(V)/Hierarchy.vo
$(V)/RouteSeal.vo: $(V)/RouteIndex.vo $(V)/LibraryIndex.vo
$(V)/PlacementTrace.vo: $(V)/Hierarchy.vo
$(V)/InstanceName.vo: $(V)/RouteSeal.vo
$(V)/PortRules.vo: $(V)/RouteSeal.vo
$(V)/PinMap.vo: $(V)/PortRules.vo $(V)/InstanceName.vo $(V)/WaveCircuit.vo
$(V)/ClockIndex.vo: $(V)/RouteSeal.vo
$(V)/ClockTree.vo: $(V)/ClockIndex.vo $(V)/WaveCircuit.vo
$(V)/WireLevels.vo: $(V)/RouteSeal.vo $(V)/WaveCircuit.vo
$(V)/ClockPhases.vo: $(V)/WireLevels.vo $(V)/ClockTree.vo $(V)/PinMap.vo
$(V)/Potential.vo: $(V)/WireLevels.vo
$(V)/RouteScene.vo: $(V)/Potential.vo $(V)/InstanceName.vo $(V)/PlacementTrace.vo $(V)/LayoutInstance.vo $(V)/PinMap.vo
$(V)/SwitchMacro.vo: $(V)/RouteScene.vo $(V)/ClockPhases.vo
$(V)/PadSample.vo: $(V)/SwitchMacro.vo $(V)/GateDialogue.vo
$(V)/MacroHistory.vo: $(V)/PadSample.vo
$(V)/CutState.vo: $(V)/SwitchMacro.vo
$(V)/MacroRun.vo: $(V)/CutState.vo $(V)/MacroHistory.vo
$(V)/MetalProof.vo: $(V)/MacroRun.vo
.PHONY: metal-report metal-replay metal-audit
metal-report: $(V)/MetalProof.vo $(V)/MetalAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/MetalAudit.v >$(B)/metal-assumptions.log
	python3 formal/scripts/assumptions.py formal/layout/assumptions.txt $(B)/metal-assumptions.log 55
metal-replay: $(V)/MetalProof.vo
	ulimit -s 262144 && coqchk -bytecode-compiler yes $(LOAD) WAFER.MetalProof >$(B)/metal-replay.log 2>&1 || { tail -20 $(B)/metal-replay.log; exit 1; }
	for t in MetalProof.routed MacroRun.join RouteScene.extracted ClockPhases.sample LayoutInstance.hierarchical_lvs Routed.powered_macro; do \
	  grep -Fx "  checking cst:WAFER.$${t%.*}.$$t" $(B)/metal-replay.log || exit 1; done
	tail -1 $(B)/metal-replay.log
metal-audit: metal-report metal-replay
$(V)/Panel.vo: $(V)/MacroRun.vo $(V)/TreeBenchCalls.vo
$(V)/PanelBoot.vo: $(V)/Panel.vo $(V)/WAFERProof.vo
$(V)/PanelTurn.vo: $(V)/PanelBoot.vo
$(V)/PanelSeries.vo: $(V)/PanelTurn.vo
$(V)/PanelSchedule.vo: $(V)/PanelSeries.vo
$(V)/PanelSystem.vo: $(V)/PanelSchedule.vo
$(V)/PanelStartup.vo: $(V)/PanelBoot.vo
$(V)/PanelBus.vo: $(V)/Panel.vo
$(V)/PanelClient.vo: $(V)/PanelBus.vo $(V)/TreeClientCalls.vo
$(V)/PanelEnvironment.vo: $(V)/PanelStartup.vo $(V)/PanelClient.vo
$(V)/ReleaseProof.vo: $(V)/PanelEnvironment.vo $(V)/PanelSystem.vo $(V)/MetalProof.vo
.PHONY: panel-report panel-witness wafer-audit wafer-replay
panel-report: $(V)/ReleaseProof.vo $(V)/PanelAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/PanelAudit.v >$(B)/panel-assumptions.log
	python3 formal/scripts/assumptions.py formal/corpus/assumptions.txt $(B)/panel-assumptions.log 57
$(V)/PanelExamples.vo: $(V)/ReleaseProof.vo $(V)/TreeExamples.vo
panel-witness: $(V)/PanelExamples.vo $(V)/PanelWitness.v
	coqc $(FLAGS) $(LOAD) $(V)/PanelWitness.v >$(B)/witness-assumptions.log
	python3 formal/scripts/assumptions.py formal/corpus/assumptions.txt $(B)/witness-assumptions.log 15
.PHONY: wafer-report
$(V)/WAFERRelease.vo: $(V)/HostedRefusal.vo $(V)/PanelExamples.vo $(V)/BoardScope.vo $(V)/ArenaPanel.vo
wafer-report: $(V)/WAFERRelease.vo $(V)/WAFERReleaseAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/WAFERReleaseAudit.v >$(B)/wafer-assumptions.log
	python3 formal/scripts/assumptions.py formal/corpus/assumptions.txt $(B)/wafer-assumptions.log 4
wafer-replay: $(V)/WAFERRelease.vo $(V)/Faults.vo $(V)/DeviceFaults.vo $(V)/LayoutFaults.vo
	ulimit -s 262144 && coqchk -bytecode-compiler yes $(LOAD) WAFER.WAFERRelease \
	  WAFER.Faults WAFER.DeviceFaults WAFER.LayoutFaults \
	  >$(B)/wafer-replay.log 2>&1 || { tail -20 $(B)/wafer-replay.log; exit 1; }
	for t in PanelExamples.transactions ReleaseProof.wafer PanelStartup.precise PanelSystem.complete PanelSystem.partial PanelSystem.sound \
	  WAFERRelease.wafer WAFERRelease.complete WAFERRelease.denied \
	  HostedDemo.callbacks HostedRefusal.trapping_start HostedSystem.wafer HostedScope.any HostedProgress.extends HostedCalls.physical HostedPanel.correct HostedExecute.checked \
	  BoardScope.release BoardImage.observed BoardImage.routed ArenaPanel.route ArenaProof.bounded \
	  Faults.mapping Faults.gate_input Faults.output_enable Faults.polarity DeviceFaults.wrong_well \
	  LayoutFaults.without_via LayoutFaults.added_bridge \
	  PanelEnvironment.correct PanelClient.correct MetalProof.routed MacroRun.join RouteScene.extracted \
	  ClockPhases.sample LayoutInstance.hierarchical_lvs Routed.powered_macro WAFERProof.wafer \
	  TreeEnvironment.correct TreeExamples.addition TreeExamples.callbacks TreeRunner.sealed; do \
	  grep -Fx "  checking cst:WAFER.$${t%.*}.$$t" $(B)/wafer-replay.log || exit 1; done
	tail -1 $(B)/wafer-replay.log
wafer-audit: rtl-check silicon-report layout-negative \
             tree-report tree-system-report tree-runner-report metal-report panel-report panel-witness \
             hosted-report board-report wafer-report wafer-replay
$(V)/RelaySteps.vo: $(V)/EchoHost.vo $(V)/Install.vo
$(V)/RelayWorld.vo: $(V)/RelayFixed.vo $(V)/HostCatalog.vo $(V)/Entry.vo
$(V)/RelayCases.vo: $(V)/RelayWorld.vo
$(V)/TreeLedger.vo: $(V)/TreeDuration.vo
$(V)/RelayFees.vo: $(V)/TreeLedger.vo $(V)/RelayWorld.vo
$(V)/RelayCatalog.vo: $(V)/RelayWorld.vo
$(V)/RelayGate.vo: $(V)/RelayCatalog.vo $(V)/TreeClient.vo $(V)/TreeProfile.vo
$(V)/RelayFunds.vo: $(V)/RelayFees.vo $(V)/RelayCases.vo
$(V)/RelayImage.vo: $(V)/RelayWorld.vo
$(V)/PulseRun.vo: $(V)/QuickClock.vo
$(V)/RelayBank.vo: $(V)/RelayImage.vo
$(V)/RelayEqual.vo: $(V)/RelayBank.vo $(V)/RelayFixed.vo
$(V)/RelayFixed.vo: $(V)/RelaySteps.vo
$(V)/RelayPromise.vo: $(V)/RelayBank.vo $(V)/RelayFixed.vo
$(V)/RelayScreen.vo: $(V)/PulseRun.vo $(V)/RelayEqual.vo $(V)/RelayPromise.vo
$(V)/RelayClock.vo: $(V)/RelayGate.vo $(V)/RelayFees.vo $(V)/RelayScreen.vo $(V)/PanelEnvironment.vo
$(V)/RelayRack.vo: $(V)/RelayClock.vo
$(V)/RelayTurn.vo: $(V)/RelayRack.vo
$(V)/RelayLaunch.vo: $(V)/RelayTurn.vo
$(V)/RelayChain.vo: $(V)/RelayLaunch.vo
$(V)/RelayTest.vo: $(V)/RelayClock.vo $(V)/RelayCases.vo
$(V)/RelayExamples.vo: $(V)/RelayChain.vo $(V)/RelayTest.vo $(V)/RelayFunds.vo $(V)/ReleaseProof.vo

.PHONY: relay-report relay-replay relay-audit
relay-report: $(V)/RelayExamples.vo $(V)/RelayAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/RelayAudit.v >$(B)/relay-assumptions.log
	python3 formal/scripts/assumptions.py formal/corpus/assumptions.txt $(B)/relay-assumptions.log 44
relay-replay: $(V)/RelayExamples.vo
	ulimit -s 262144 && coqchk -bytecode-compiler yes $(LOAD) WAFER.RelayExamples >$(B)/relay-replay.log 2>&1 || { tail -20 $(B)/relay-replay.log; exit 1; }
	for t in RelayExamples.routed RelayChain.all RelayClock.funded RelayRack.updated RelayLaunch.entered RelayTurn.play \
	  RelayTest.linking RelayTest.imports RelayTest.elem RelayTest.exports RelayFunds.linking RelayFunds.imports \
	  RelayFunds.elem RelayFunds.exports RelayScreen.checked RelaySteps.executes TreeLedger.bounded ReleaseProof.wafer \
	  MetalProof.routed LayoutInstance.hierarchical_lvs Routed.powered_macro; do \
	  grep -Fx "  checking cst:WAFER.$${t%.*}.$$t" $(B)/relay-replay.log || exit 1; done
	tail -1 $(B)/relay-replay.log
relay-audit: relay-report relay-replay

include formal/arena.mk
include formal/hosted.mk

$(B)/board.words: board/wafer.bin formal/release/board.py | $(V)
	python3 formal/release/board.py $< $@
$(V)/BoardReplay.vo: $(V)/PulseRun.vo $(V)/MetalProof.vo $(V)/Choice.vo
$(V)/BoardImage.vo: $(V)/BoardReplay.vo $(B)/board.words $(PLUG)/wafer_data.cmxs
$(V)/BoardScope.vo: $(V)/BoardImage.vo $(V)/ReleaseProof.vo

.PHONY: board-report board-replay board-audit
board-report: $(V)/BoardScope.vo $(V)/BoardAudit.v
	python3 formal/release/opcodes.py
	coqc $(FLAGS) $(LOAD) $(V)/BoardAudit.v >$(B)/board-assumptions.log
	python3 formal/scripts/assumptions.py formal/corpus/assumptions.txt $(B)/board-assumptions.log 99
board-replay: $(V)/BoardScope.vo
	ulimit -s 262144 && coqchk -bytecode-compiler yes $(LOAD) WAFER.BoardScope >$(B)/board-replay.log 2>&1 || { tail -20 $(B)/board-replay.log; exit 1; }
	for t in BoardScope.release BoardScope.arithmetic BoardScope.classified BoardScope.admitted BoardImage.routed \
	  BoardImage.outputs BoardImage.fetched BoardImage.observed BoardImage.inverted BoardReplay.powered BoardReplay.metal \
	  ReleaseProof.wafer MetalProof.routed LayoutInstance.hierarchical_lvs Routed.powered_macro; do \
	  grep -Fx "  checking cst:WAFER.$${t%.*}.$$t" $(B)/board-replay.log || exit 1; done
	tail -1 $(B)/board-replay.log
board-audit: board-report board-replay
