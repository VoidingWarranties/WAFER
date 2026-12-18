.DEFAULT_GOAL := check
SHELL := /bin/bash
RTL = src/integer.v src/float.v src/numeric.v
.PHONY: numeric
numeric: build/num/Vwasm_numeric
	$< $(N)

build/num/Vwasm_numeric: $(RTL) test/numeric.cpp
	mkdir -p build
	verilator -cc --exe --build -j 4 -CFLAGS "-std=c++20" --Mdir build/num --top-module wasm_numeric $(RTL) $(abspath test/numeric.cpp)

TOP = tt_um_wasm1_sable
SOURCES = $(RTL) src/project.v
.PHONY: lint synth
lint:
	verilator --lint-only -Wall -Wno-DECLFILENAME --top-module $(TOP) $(SOURCES)
	iverilog -g2012 -Wall -tnull -s $(TOP) $(SOURCES)

synth:
	mkdir -p build
	test -f "$(LIBERTY)"
	yosys -ql build/synth.log -p 'read_verilog $(SOURCES); synth -flatten -top $(TOP) -noabc; dfflibmap -liberty $(LIBERTY); abc -liberty $(LIBERTY); clean; stat -liberty $(LIBERTY); write_verilog -noattr -noexpr build/mapped.v'
	grep -A2 'Chip area' build/synth.log

.PHONY: sim
sim: build/rtl/libsable.so
build/rtl/libsable.so: $(SOURCES) test/pins.cpp
	mkdir -p build
	verilator -cc --exe --build -j 4 -CFLAGS "-fPIC" -LDFLAGS "-shared" --Mdir build/rtl --top-module $(TOP) $(SOURCES) $(abspath test/pins.cpp) -o libsable.so

.PHONY: spec
spec: sim
	test -d "$(CORE)"
	PYTHONPATH=tools python3 test/spec.py "$(CORE)"

.PHONY: integration smoke check demo
integration: sim
	PYTHONPATH=tools:board python3 test/integration.py -v
smoke:
	$(MAKE) -C test
check: lint numeric integration smoke replay
demo: sim
	wat2wasm examples/factorial.wat -o build/factorial.wasm
	python3 tools/run.py build/factorial.wasm fac 10 --seed 77
	wat2wasm examples/length.wat -o build/length.wasm
	python3 tools/run.py build/length.wasm length

.PHONY: formal
formal:
	mkdir -p build
	yosys -ql build/formal.log -p 'read_verilog -formal $(SOURCES) test/protocol.v; prep -flatten -top protocol; chformal -lower; memory_map; opt_clean; sat -seq 2 -prove-asserts -verify'
	grep SUCCESS build/formal.log

.PHONY: trace replay gates
trace: sim
	PYTHONPATH=tools:board python3 test/sweep.py

replay: trace
	iverilog -g2012 -s replay -o build/replay $(SOURCES) test/replay.v
	vvp build/replay

CELLS = $(PDK_ROOT)/sky130A/libs.ref/sky130_fd_sc_hd/verilog
NETLIST ?= runs/wokwi/final/pnl/$(TOP).pnl.v
gates: trace
	iverilog -g2012 -s replay -DGL_TEST -DFUNCTIONAL -DUSE_POWER_PINS -DSIM -DUNIT_DELAY=\#1 -o build/gates $(CELLS)/primitives.v $(CELLS)/sky130_fd_sc_hd.v $(NETLIST) test/replay.v
	vvp build/gates
