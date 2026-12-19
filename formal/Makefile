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
	cd $(B) && coqc -q -R deps/koika/coq Koika -Q Sable Sable Extract.v

$(B)/emit: $(B)/circuit.ml formal/rtl/emit.ml
	cp formal/rtl/emit.ml $(B)/
	cd $(B) && ocamlfind ocamlopt -package zarith -linkpkg -w -3 -o emit circuit.mli circuit.ml emit.ml

$(B)/sable.v: $(B)/emit
	$< >$@

$(B)/numeric.v: $(B)/emit
	$< --numeric >$@

.PHONY: rtl
rtl: $(B)/sable.v $(B)/numeric.v

TOP := tt_um_wasm1_sable
RUN := $(B)/build
.PHONY: rtl-lint sim numeric integration differential limits spec testfloat
rtl-lint: rtl
	verilator --lint-only -Wall -Wno-DECLFILENAME --top-module $(TOP) $(B)/sable.v
	verilator --lint-only -Wall -Wno-DECLFILENAME --top-module wasm_numeric $(B)/numeric.v
	iverilog -g2005 -Wall -tnull -s $(TOP) $(B)/sable.v

$(RUN)/num/Vwasm_numeric: $(B)/numeric.v test/numeric.cpp
	mkdir -p $(RUN)
	verilator -cc --exe --build -j $(JOBS) -CFLAGS "-std=c++20" --Mdir $(RUN)/num \
	  --top-module wasm_numeric $< $(abspath test/numeric.cpp)

$(RUN)/rtl/libsable.so: $(B)/sable.v test/pins.cpp
	mkdir -p $(RUN)
	verilator -cc --exe --build -j $(JOBS) -CFLAGS "-fPIC" -LDFLAGS "-shared" \
	  --Mdir $(RUN)/rtl --top-module $(TOP) $< $(abspath test/pins.cpp) -o libsable.so

# Use the same pin driver in an isolated build tree. Do not replace the
# reference libraries, generated test modules, or the saved WG report.
$(B)/tools/run.py: tools/run.py
	mkdir -p $(B)/tools
	cp $< $@

sim: $(RUN)/rtl/libsable.so $(B)/tools/run.py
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
rtl-equiv: $(B)/sable.v
	python3 formal/scripts/rtl_compare.py
	python3 formal/scripts/rtl_compare.py --mutate

.PHONY: synth
synth: $(B)/sable.v
	test -f "$(LIBERTY)"
	yosys -ql $(B)/synth.log -p 'read_verilog $<; synth -flatten -top $(TOP) -noabc; dfflibmap -liberty $(LIBERTY); abc -liberty $(LIBERTY); clean; stat -liberty $(LIBERTY); write_verilog -noattr -noexpr $(B)/mapped.v'
	grep -A2 'Chip area' $(B)/synth.log
$(V)/ProcessorAudit.vo: $(V)/Combinational.vo
.PHONY: rtl-check processor-audit
rtl-check: rtl-lint
	cmp $(B)/sable.v src/sable.v
	cmp $(B)/numeric.v formal/rtl/numeric_test.v
processor-audit: $(V)/Combinational.vo $(V)/ProcessorAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/ProcessorAudit.v >$(B)/processor-assumptions.log
	python3 formal/scripts/assumptions.py formal/rtl/assumptions.txt $(B)/processor-assumptions.log 6
	coqchk -silent $(LOAD) Sable.Combinational

$(V)/BootDecode.vo: $(V)/Reader.vo $(WC)

$(V)/BootFiles.v: formal/scripts/embed_boot.py boot/prepare.json boot/prepare.wasm tools/boot.py | $(V)
	PYTHONPATH=tools python3 $< >$@
$(V)/BootImage.vo: $(V)/BootDecode.vo $(V)/BootFiles.vo
$(V)/BootInstance.vo: $(V)/BootImage.vo

.PHONY: boot-audit
boot-audit: $(V)/BootInstance.vo $(V)/BootAudit.v
	coqc $(FLAGS) $(LOAD) $(V)/BootAudit.v > $(B)/boot-assumptions.log
	python3 formal/scripts/assumptions.py formal/boot-assumptions.txt $(B)/boot-assumptions.log 4
	coqchk -silent $(LOAD) Sable.BootInstance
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
	coqchk -silent $(LOAD) Sable.GuardBits Sable.Transactions

$(V)/Transactions.vo: $(V)/Wire.vo
$(V)/Combinational.vo: $(V)/Processor.vo
$(V)/Blast.vo: $(V)/Combinational.vo
$(V)/Symbolic.vo: $(V)/Blast.vo
$(V)/Aig.vo: $(V)/Symbolic.vo
$(V)/Pins.vo: $(V)/Symbolic.vo
$(B)/reference.ml: formal/gates/ExtractPins.v $(V)/Pins.vo
	cp $< $(B)/
	cd $(B) && coqc -q -R deps/koika/coq Koika -Q Sable Sable ExtractPins.v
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
	coqchk -bytecode-compiler yes -silent $(LOAD) Sable.Reference
$(V)/Resolution.vo: $(V)/Aig.vo
$(V)/Compare.vo: $(V)/Reference.vo $(V)/Resolution.vo
