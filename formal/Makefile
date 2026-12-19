# SPDX-License-Identifier: Apache-2.0
# Invoke from the project root, e.g. make -f formal/Makefile pilot
SHELL := /bin/bash
LIBERTY ?= $(PDK_ROOT)/sky130A/libs.ref/sky130_fd_sc_hd/lib/sky130_fd_sc_hd__tt_025C_1v80.lib
B := build/rocq
V := $(B)/Sable
P := $(B)/pilot
D := $(B)/deps
LOAD := -R $(D)/koika/coq Koika -R $(D)/wasm/theories Wasm -Q $(V) Sable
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

$(WC): | dependencies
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

.PRECIOUS: $(V)/%.v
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
	coqchk -silent $(LOAD) Sable.Pilot

HD := $(PDK_ROOT)/sky130A/libs.ref/sky130_fd_sc_hd/verilog
.PHONY: pilot-sim
pilot-sim: $(V)/PilotFiles.v
	sed 's/module slice(/module mutated(/' $(P)/mutant.v >$(P)/mutated.v
	iverilog -g2012 -DFUNCTIONAL -DUNIT_DELAY= -s pilot_tb -o $(P)/sim \
	  $(HD)/primitives.v $(HD)/sky130_fd_sc_hd.v $(P)/mapped.v $(P)/mutated.v formal/pilot/tb.v
	vvp $(P)/sim
