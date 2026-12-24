.DEFAULT_GOAL := check
SHELL := /bin/bash
CLANG ?= clang
NEXTPNR_ICE40 ?= nextpnr-ice40
RTL = formal/rtl/numeric_test.v
.PHONY: numeric testfloat
numeric: build/num/Vwasm_numeric
	$< $(N)

TESTFLOAT_LEVEL ?= 1
testfloat: build/num/Vwasm_numeric
	python3 test/testfloat.py --level $(TESTFLOAT_LEVEL)

build/num/Vwasm_numeric: $(RTL) test/numeric.cpp
	mkdir -p build
	verilator -cc --exe --build -j 4 -CFLAGS "-std=c++20" --Mdir build/num --top-module wasm_numeric $(RTL) $(abspath test/numeric.cpp)

TOP = tt_um_wasm1_wafer
SKY := targets/sky27a
SOURCES = src/wafer.v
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
sim: build/rtl/libwafer.so
build/rtl/libwafer.so: $(SOURCES) test/pins.cpp
	mkdir -p build
	verilator -cc --exe --build -j 4 -CFLAGS "-fPIC" -LDFLAGS "-shared" --Mdir build/rtl --top-module $(TOP) $(SOURCES) $(abspath test/pins.cpp) -o libwafer.so

WG_JOBS ?= 1
.PHONY: spec differential
spec: sim
	test -d "$(CORE)"
	PYTHONPATH=tools python3 test/spec.py --jobs "$(WG_JOBS)" "$(CORE)"

differential: sim
	PYTHONPATH=tools python3 test/differential.py

.PHONY: integration limits smoke check demo demo-hdl demo-c companion companion-synth companion-gates companion-route
integration: sim
	PYTHONPATH=tools:board python3 test/integration.py -v
limits: sim
	PYTHONPATH=tools:board python3 test/limits.py
smoke:
	$(MAKE) -C test
check: lint numeric integration smoke replay differential

demo-hdl:
	mkdir -p build
	iverilog -g2012 -Iexamples/rom -s store_tb -o build/demo-hdl $(SOURCES) fpga/wafer_store.v test/store_tb.v
	cd examples/rom && vvp ../../build/demo-hdl +result=375f00 +status=0

demo-c: sim
	$(CLANG) --target=wasm32 -mcpu=mvp -Oz -nostdlib -Wl,--no-entry,--strip-all,-z,stack-size=2048,--initial-memory=65536 examples/checksum.c -o build/checksum.wasm
	PYTHONPATH=tools python3 -c 'from run import Simulator; s = Simulator(seed=5); n = s.invoke(s.instantiate("build/checksum.wasm"), "checksum"); print(hex(n), s.cycles, "clocks"); assert n == 0xcbf43926'
	python3 tools/fpga.py build/checksum.wasm checksum --out build/checkapp
	iverilog -g2012 -s store_tb -Ibuild/checkapp -o build/checkapp/sim $(SOURCES) fpga/wafer_store.v test/store_tb.v
	cd build/checkapp && vvp sim +result=cbf43926 +status=0

companion:
	PYTHONPATH=tools python3 test/companion.py

YOSYS_DATDIR ?= $(dir $(shell command -v yosys))../share/yosys
ICE_CELLS = $(abspath $(YOSYS_DATDIR))/ice40/cells_sim.v
companion-synth:
	mkdir -p build/fpga
	wat2wasm examples/factorial.wat -o build/fpga/fac.wasm
	python3 tools/fpga.py build/fpga/fac.wasm fac 10
	cd build/fpga && verilator -Wall --lint-only -I. ../../fpga/wafer_store.v
	cd build/fpga && yosys -ql synth.log -p 'read_verilog ../../fpga/wafer_store.v; synth_ice40 -top wafer_store -json host.json; check -assert; stat; write_verilog -noattr -noexpr host.v'
	grep -A18 '=== wafer_store ===' build/fpga/synth.log | tail -19
	iverilog -g2012 -DNO_ICE40_DEFAULT_ASSIGNMENTS -s store_tb -o build/fpga/synth_tb $(ICE_CELLS) build/fpga/host.v $(SOURCES) test/store_tb.v
	vvp build/fpga/synth_tb +result=375f00 +status=0

companion-route: companion-synth
	cd build/fpga && $(NEXTPNR_ICE40) --hx8k --package ct256 --json host.json --freq 10 --seed 1 --pcf-allow-unconstrained --report place.json >place.log 2>&1 || { tail -20 place.log; exit 1; }
	grep 'Max frequency' build/fpga/place.log | tail -1

demo: sim
	wat2wasm examples/factorial.wat -o build/factorial.wasm
	python3 tools/run.py build/factorial.wasm fac 10 --seed 77
	wat2wasm examples/length.wat -o build/length.wasm
	python3 tools/run.py build/length.wasm length

NUMERIC_PROOFS = progress fast-numeric bitops muldiv trunc fp-setup integral fp-steps rounding
CONTROL_PROOFS = transfer encoding control
.PHONY: formal mutations $(NUMERIC_PROOFS) $(CONTROL_PROOFS)
$(NUMERIC_PROOFS) $(CONTROL_PROOFS):
	mkdir -p build
	yosys -ql build/$@.log test/$(subst -,_,$@).ys
	grep SUCCESS build/$@.log

# A failing monitor is only a useful control after the clean RTL passed.
mutations: formal
	mkdir -p build
	python3 test/mutations.py > build/mutations.log 2>&1 || { cat build/mutations.log; exit 1; }
	cat build/mutations.log

# Check the generated core and its numeric view without requiring Git history.
formal: $(NUMERIC_PROOFS) $(CONTROL_PROOFS)
	mkdir -p build
	yosys -ql build/formal.log test/protocol.ys
	grep SUCCESS build/formal.log

UNPOWERED ?= runs/wokwi/final/nl/$(TOP).nl.v
SKY_LIB = $(PDK_ROOT)/sky130A/libs.ref/sky130_fd_sc_hd/lib/sky130_fd_sc_hd__tt_025C_1v80.lib
.PHONY: equiv io-timing
equiv:
	python3 $(SKY)/verify/equiv.py "$(UNPOWERED)" "$(SKY_LIB)" $(SOURCES)

.PHONY: gate-sim gate-spec
gate-sim: equiv sim
	verilator -cc --exe --build -j 2 --prefix Vwafer_cells --Mdir build/sky130 \
	  -CFLAGS "-fPIC -I$(abspath build/rtl) -DWAFER_GATE_COMPARE" \
	  -LDFLAGS "-shared $(abspath build/rtl/V$(TOP)__ALL.a)" \
	  --top-module $(TOP) build/equiv/gates.v $(abspath test/pins.cpp) -o libwafer.so

gate-spec: gate-sim
	test -d "$(CORE)"
	PYTHONPATH=tools python3 test/spec.py --jobs "$(WG_JOBS)" --gates "$(CORE)"

io-timing:
	python3 $(SKY)/verify/io_timing.py

.PHONY: trace replay replay-hdl gates
trace: sim
	PYTHONPATH=tools:board python3 test/sweep.py

replay: trace replay-hdl

replay-hdl:
	mkdir -p build
	iverilog -g2012 -s replay -o build/replay $(SOURCES) test/replay.v
	vvp build/replay

CELLS = $(PDK_ROOT)/sky130A/libs.ref/sky130_fd_sc_hd/verilog
NETLIST ?= runs/wokwi/final/pnl/$(TOP).pnl.v
GATE_DEFINES = -DGL_TEST -DFUNCTIONAL -DUSE_POWER_PINS -DSIM -DUNIT_DELAY=\#1
GATE_SOURCES = $(CELLS)/primitives.v $(CELLS)/sky130_fd_sc_hd.v $(NETLIST)
STA ?= sta
.PHONY: gate-model activity power
gate-model:
	mkdir -p build
	iverilog -g2012 -s replay $(GATE_DEFINES) -o build/gates $(GATE_SOURCES) test/replay.v

gates: trace gate-model
	vvp build/gates

activity: gate-model
	vvp build/gates +activity

power: activity
	$(STA) -no_init -no_splash -exit $(SKY)/verify/power.tcl >build/power.log 2>&1 || { tail -25 build/power.log; exit 1; }
	grep -Eq '^vcd +[1-9][0-9]*$$' build/power.log
	grep -Eq '^unannotated +0$$' build/power.log
	grep -E '^Power with|^Annotated|^Total' build/power.log

companion-gates: companion-synth
	iverilog -g2012 -s store_tb $(GATE_DEFINES) -DNO_ICE40_DEFAULT_ASSIGNMENTS -o build/fpga/gates $(ICE_CELLS) build/fpga/host.v $(GATE_SOURCES) test/store_tb.v
	vvp build/fpga/gates +result=375f00 +status=0

.PHONY: timed
timed:
	PDK_ROOT="$(PDK_ROOT)" VIEWS="$(or $(VIEWS),runs/wokwi/final)" python3 $(SKY)/verify/sdf.py

.PHONY: signoff
signoff:
	python3 $(SKY)/verify/signoff.py

.PHONY: layout-check stream-check
layout-check:
	python3 $(SKY)/verify/layout.py

stream-check:
	python3 $(SKY)/verify/streamout.py

.PHONY: standalone
standalone:
	python3 tools/standalone.py
	iverilog -g2005 -Wall -tnull -s $(TOP) build/wasm1-core.v
	iverilog -g2012 -Wall -s store_tb -o build/standalone build/wasm1-demo.v
	cd build && vvp standalone

.PHONY: guide
guide:
	mkdir -p build
	typst compile --root . docs/guide.typ build/guide.pdf

# Kernel-checked proof development is separate from the Yosys SAT harnesses.
.PHONY: rocq-pilot rocq-audit
rocq-pilot:
	$(MAKE) -f formal/Makefile pilot pilot-sim

rocq-audit:
	$(MAKE) -f formal/Makefile audit

# Optional diagnostic for the original, cycle-compatible architecture.
.PHONY: compare-rtl rocq-rtl rocq-update
compare-rtl:
	python3 formal/scripts/rtl_compare.py --candidate src/wafer.v
	python3 formal/scripts/rtl_compare.py --candidate src/wafer.v --mutate

rocq-rtl:
	$(MAKE) -f formal/Makefile rtl-check processor-audit

rocq-update:
	$(MAKE) -f formal/Makefile rtl
	cp build/rocq/wafer.v src/wafer.v
	cp build/rocq/numeric.v formal/rtl/numeric_test.v

.PHONY: boot-build boot-update boot-check
BOOT_CFLAGS := --target=wasm32 -mcpu=mvp -Oz -ffreestanding -nostdlib -fno-builtin \
	-std=c11 -Wall -Wextra -Werror -Wl,--no-entry,--strip-all,-z,stack-size=65536 \
	-Wl,--initial-memory=8388608,--max-memory=8388608 \
	-Wl,--export=candidate,--export=catalog,--export=journal,--export=report
build/boot/prepare.wasm: boot/prepare.c Makefile
	mkdir -p build/boot
	$(CLANG) $(BOOT_CFLAGS) $< -o $@

build/boot/prepare.json: build/boot/prepare.wasm boot/freeze.py tools/wafer.py
	PYTHONPATH=tools python3 boot/freeze.py $< $@
boot-build: build/boot/prepare.json
boot-update: boot-build
	cp build/boot/prepare.{wasm,json} boot/
boot-check: boot-build
	cmp boot/prepare.wasm build/boot/prepare.wasm
	cmp boot/prepare.json build/boot/prepare.json

.PHONY: boot-spec boot-test
boot-spec: sim
	test -d "$(CORE)"
	PYTHONPATH=tools python3 test/spec.py --jobs "$(WG_JOBS)" --boot "$(CORE)"

boot-test: sim
	PYTHONPATH=tools:board python3 test/boot_test.py -v

.PHONY: rocq-boot
rocq-boot:
	$(MAKE) -f formal/Makefile boot-audit

GUARD_RTL = fpga/wafer_guard.v fpga/guard_table.vh
.PHONY: guard guard-test guard-lint
guard: build/guard/guard.so
guard-lint:
	verilator --lint-only -Wall -Ifpga fpga/wafer_guard.v
	iverilog -g2005 -Wall -Ifpga -tnull fpga/wafer_guard.v
build/guard/guard.so: $(GUARD_RTL) $(SOURCES) test/guard.cpp test/guard_top.v
	mkdir -p build
	verilator -cc --exe --build -j 2 -Wall -Wno-DECLFILENAME -Ifpga -CFLAGS "-fPIC" \
	  -LDFLAGS "-shared" --Mdir build/guard --top-module guard_top \
	  $(SOURCES) fpga/wafer_guard.v test/guard_top.v $(abspath test/guard.cpp) -o guard.so
guard-test: guard-lint guard
	PYTHONPATH=tools:board python3 test/guard.py -v

.PHONY: guard-cert-test
guard-cert-test: guard boot-checker
	PYTHONPATH=tools:board python3 test/guard_checked.py -v

.PHONY: station station-test station-spec
station: guard
	python3 $(SKY)/rocq/bundle.py --pdk
	$(MAKE) -f formal/Makefile PNL="$(PINNED).v" GDS="$(PINNED).gds" station
station-test: station
	python3 test/station.py -v
	PYTHONPATH=tools python3 test/station_host.py -v
station-spec: station
	test -d "$(CORE)"
	PYTHONPATH=tools python3 test/station_spec.py "$(CORE)"

.PHONY: guard-formal
guard-formal:
	mkdir -p build
	yosys -ql build/guard-sat.log test/guard.ys
	grep SUCCESS build/guard-sat.log
.PHONY: guard-negative guard-synth rocq-guard
guard-negative:
	python3 test/guard_mutations.py

guard-synth:
	mkdir -p build/guard
	yosys -ql build/guard/synth.log -p 'read_verilog -Ifpga fpga/wafer_guard.v; synth_ice40 -top wafer_guard -json build/guard/store.json; check -assert; stat'
	grep 'SB_LUT4 ' build/guard/synth.log | tail -1

rocq-guard:
	$(MAKE) -f formal/Makefile guard-audit

.PHONY: rocq-reference
rocq-reference:
	$(MAKE) -f formal/Makefile reference-audit

.PHONY: rocq-macro
rocq-macro:
	$(MAKE) -f formal/Makefile macro-audit

.PHONY: rocq-devices
rocq-devices:
	$(MAKE) -f formal/Makefile device-audit

.PHONY: rocq-cells
rocq-cells:
	$(MAKE) -f formal/Makefile cells-audit

.PHONY: rocq-layout rocq-silicon
rocq-layout:
	$(MAKE) -f formal/Makefile layout-audit
rocq-silicon:
	$(MAKE) -f formal/Makefile silicon-audit

.PHONY: rocq-clock rocq-add
rocq-clock:
	$(MAKE) -f formal/Makefile clock-audit
rocq-add:
	$(MAKE) -f formal/Makefile add-audit

.PHONY: rocq-upstream
rocq-upstream:
	$(MAKE) -f formal/Makefile upstream
.PHONY: rocq-model
rocq-model:
	$(MAKE) -f formal/Makefile model-audit

.PHONY: rocq-memory
rocq-memory:
	$(MAKE) -f formal/Makefile memory-audit

# Pinned Kôika route. This does not use or overwrite runs/wokwi.
RELEASE := build/rocq/release
# The archived GDS retains the top cell name recorded at tapeout preparation.
RELEASE_TOP = $(shell python3 -c 'import json; print(json.load(open("$(SKY)/rocq/route.json"))["top"])')
PINNED = $(RELEASE)/tt_submission/$(RELEASE_TOP)
.PHONY: release-files release-signoff release-evidence rocq-release rocq-metal rocq-wafer
release-evidence:
	python3 $(SKY)/rocq/evidence.py
	python3 -m unittest discover -s $(SKY)/verify -p release_evidence.py

release-files:
	python3 $(SKY)/rocq/bundle.py --full

release-signoff: release-files
	python3 $(SKY)/verify/signoff.py $(RELEASE)/layout
	python3 $(SKY)/verify/layout.py $(RELEASE)/tt_submission
	ROUTE_TOP=$(RELEASE_TOP) python3 $(SKY)/verify/streamout.py $(RELEASE)/layout --submission $(RELEASE)/tt_submission

rocq-release:
	python3 $(SKY)/rocq/bundle.py --pdk
	$(MAKE) -f formal/Makefile PNL="$(PINNED).v" GDS="$(PINNED).gds" release-audit

rocq-metal:
	python3 $(SKY)/rocq/bundle.py --pdk
	$(MAKE) -f formal/Makefile PNL="$(PINNED).v" GDS="$(PINNED).gds" metal-audit

# Check the complete derivation with one recursive kernel replay.
rocq-wafer:
	python3 $(SKY)/rocq/bundle.py --pdk
	$(MAKE) -f formal/Makefile PNL="$(PINNED).v" GDS="$(PINNED).gds" wafer-audit

.PHONY: relay-cases rocq-relay corpus-coverage
corpus-coverage:
	test -d "$(CORE)"
	PYTHONPATH=tools:test python3 formal/corpus/coverage.py "$(CORE)"
relay-cases:
	test -d "$(CORE)"
	PYTHONPATH=tools:test python3 formal/corpus/relay.py "$(CORE)"
rocq-relay: relay-cases
	python3 $(SKY)/rocq/bundle.py --pdk
	$(MAKE) -f formal/Makefile PNL="$(PINNED).v" GDS="$(PINNED).gds" relay-audit

.PHONY: rocq-profiles
rocq-profiles:
	test -d "$(CORE)"
	python3 $(SKY)/rocq/bundle.py --pdk
	$(MAKE) -f formal/Makefile PNL="$(PINNED).v" GDS="$(PINNED).gds" arena-audit

.PHONY: rocq-mailbox
rocq-mailbox:
	python3 $(SKY)/rocq/bundle.py --pdk
	$(MAKE) -f formal/Makefile PNL="$(PINNED).v" GDS="$(PINNED).gds" hosted-audit

.PHONY: rocq-board
rocq-board:
	python3 $(SKY)/rocq/bundle.py --pdk
	$(MAKE) -f formal/Makefile PNL="$(PINNED).v" GDS="$(PINNED).gds" board-audit

.PHONY: rocq-packet
rocq-packet:
	$(MAKE) -f formal/Makefile packet-audit

.PHONY: rocq-memory-run
rocq-memory-run:
	$(MAKE) -f formal/Makefile memory-run-audit

.PHONY: rocq-leb
rocq-leb:
	$(MAKE) -f formal/Makefile leb-audit

.PHONY: rocq-instruction
rocq-instruction:
	$(MAKE) -f formal/Makefile instruction-audit

.PHONY: rocq-pages
rocq-pages:
	$(MAKE) -f formal/Makefile pages-audit

.PHONY: rocq-numeric-path
rocq-numeric-path:
	$(MAKE) -f formal/Makefile numeric-path-audit

.PHONY: rocq-direct
rocq-direct:
	$(MAKE) -f formal/Makefile direct-audit

.PHONY: rocq-comparison
rocq-comparison:
	$(MAKE) -f formal/Makefile comparison-audit

.PHONY: rocq-mul-div
rocq-mul-div:
	$(MAKE) -f formal/Makefile mul-div-audit

.PHONY: rocq-shift-count
rocq-shift-count:
	$(MAKE) -f formal/Makefile shift-count-audit

.PHONY: rocq-variables
rocq-variables:
	$(MAKE) -f formal/Makefile variables-audit

.PHONY: rocq-labels
rocq-labels:
	$(MAKE) -f formal/Makefile labels-audit

.PHONY: rocq-calls
rocq-calls:
	$(MAKE) -f formal/Makefile calls-audit

.PHONY: rocq-host-service
rocq-host-service:
	$(MAKE) -f formal/Makefile host-audit

.PHONY: rocq-float-fast
rocq-float-fast:
	$(MAKE) -f formal/Makefile float-fast-audit

.PHONY: rocq-trunc
rocq-trunc:
	$(MAKE) -f formal/Makefile trunc-audit

.PHONY: rocq-round
rocq-round:
	$(MAKE) -f formal/Makefile round-audit

.PHONY: rocq-float-convert
rocq-float-convert:
	$(MAKE) -f formal/Makefile float-convert-audit

.PHONY: rocq-integral
rocq-integral:
	$(MAKE) -f formal/Makefile integral-audit

.PHONY: rocq-float-products
rocq-float-products:
	$(MAKE) -f formal/Makefile float-products-audit

.PHONY: rocq-root
rocq-root:
	$(MAKE) -f formal/Makefile root-audit

.PHONY: rocq-float-add
rocq-float-add:
	$(MAKE) -f formal/Makefile float-add-audit

.PHONY: rocq-arithmetic
rocq-arithmetic:
	$(MAKE) -f formal/Makefile arithmetic-audit

.PHONY: rocq-progress
rocq-progress:
	$(MAKE) -f formal/Makefile progress-audit

.PHONY: rocq-activation
rocq-activation:
	$(MAKE) -f formal/Makefile activation-audit

.PHONY: rocq-execution
rocq-execution:
	$(MAKE) -f formal/Makefile execution-audit

.PHONY: rocq-behavior
rocq-behavior:
	$(MAKE) -f formal/Makefile behavior-audit

.PHONY: rocq-endpoint
rocq-endpoint:
	python3 $(SKY)/rocq/bundle.py --pdk
	$(MAKE) -f formal/Makefile PNL="$(PINNED).v" GDS="$(PINNED).gds" endpoint-audit

.PHONY: rocq-binary
rocq-binary:
	$(MAKE) -f formal/Makefile binary-audit

.PHONY: rocq-install
rocq-install:
	$(MAKE) -f formal/Makefile install-audit

.PHONY: rocq-deploy
rocq-deploy:
	$(MAKE) -f formal/Makefile deploy-audit

.PHONY: rocq-source
rocq-source:
	python3 $(SKY)/rocq/bundle.py --pdk
	$(MAKE) -f formal/Makefile PNL="$(PINNED).v" GDS="$(PINNED).gds" source-audit

.PHONY: rocq-receipt
rocq-receipt:
	$(MAKE) -f formal/Makefile receipt-audit

.PHONY: boot-checker boot-cert-test boot-cert-spec boot-cert-gate-spec
boot-checker:
	$(MAKE) -f formal/Makefile certify

boot-cert-test: sim boot-checker
	PYTHONPATH=tools:board python3 test/checker_test.py -v

boot-cert-spec: sim boot-checker
	test -d "$(CORE)"
	PYTHONPATH=tools python3 test/spec.py --jobs "$(WG_JOBS)" --checked-boot "$(CORE)"

boot-cert-gate-spec: gate-sim boot-checker
	test -d "$(CORE)"
	PYTHONPATH=tools python3 test/spec.py --jobs "$(WG_JOBS)" --gates --checked-boot "$(CORE)"

.PHONY: rocq-handover
rocq-handover:
	python3 $(SKY)/rocq/bundle.py --pdk
	$(MAKE) -f formal/Makefile PNL="$(PINNED).v" GDS="$(PINNED).gds" handover-audit

.PHONY: rocq-system
rocq-system:
	python3 $(SKY)/rocq/bundle.py --pdk
	$(MAKE) -f formal/Makefile PNL="$(PINNED).v" GDS="$(PINNED).gds" system-audit

.PHONY: rocq-serializer
rocq-serializer:
	python3 $(SKY)/rocq/bundle.py --pdk
	$(MAKE) -f formal/Makefile PNL="$(PINNED).v" GDS="$(PINNED).gds" serializer-audit

.PHONY: rocq-fpga
rocq-fpga:
	python3 $(SKY)/rocq/bundle.py --pdk
	$(MAKE) -f formal/Makefile PNL="$(PINNED).v" GDS="$(PINNED).gds" fpga-audit

.PHONY: rocq-producer
rocq-producer:
	$(MAKE) -f formal/Makefile producer-audit

.PHONY: rocq-continuous
rocq-continuous:
	python3 $(SKY)/rocq/bundle.py --pdk
	$(MAKE) -f formal/Makefile PNL="$(PINNED).v" GDS="$(PINNED).gds" continuous-audit

.PHONY: rocq-watchdog
rocq-watchdog:
	python3 $(SKY)/rocq/bundle.py --pdk
	$(MAKE) -f formal/Makefile PNL="$(PINNED).v" GDS="$(PINNED).gds" watchdog-audit

.PHONY: rocq-station
rocq-station:
	python3 $(SKY)/rocq/bundle.py --pdk
	$(MAKE) -f formal/Makefile PNL="$(PINNED).v" GDS="$(PINNED).gds" station-audit

.PHONY: rocq-rapid
rocq-rapid:
	python3 $(SKY)/rocq/bundle.py --pdk
	$(MAKE) -f formal/Makefile PNL="$(PINNED).v" GDS="$(PINNED).gds" rapid-audit

.PHONY: rocq-host rocq-host-sessions
rocq-host: rocq-host-service
	$(MAKE) rocq-host-sessions
rocq-host-sessions:
	python3 $(SKY)/rocq/bundle.py --pdk
	$(MAKE) -f formal/Makefile PNL="$(PINNED).v" GDS="$(PINNED).gds" echo-audit

.PHONY: rocq-attest rocq-host-attest rocq-tree-attest
rocq-attest: sim boot-checker
	python3 $(SKY)/rocq/bundle.py --pdk
	$(MAKE) -f formal/Makefile PNL="$(PINNED).v" GDS="$(PINNED).gds" attest

rocq-host-attest: station
	$(MAKE) -f formal/Makefile PNL="$(PINNED).v" GDS="$(PINNED).gds" host-attest

rocq-tree-attest: station tree-store
	$(MAKE) -f formal/Makefile PNL="$(PINNED).v" GDS="$(PINNED).gds" tree-attest

.PHONY: rocq-corpus corpus-capture
rocq-corpus:
	python3 $(SKY)/rocq/bundle.py --pdk
	$(MAKE) -f formal/Makefile PNL="$(PINNED).v" GDS="$(PINNED).gds" corpus

corpus-capture: sim boot-checker station
	test -d "$(CORE)"
	PYTHONPATH=tools:test python3 formal/corpus/collect.py "$(CORE)" build/corpus/input
	PYTHONPATH=tools:test python3 formal/corpus/suite.py "$(CORE)" --record
	PYTHONPATH=tools:test python3 formal/corpus/host_suite.py "$(CORE)" --record

.PHONY: tree-store tree-guard tree-lint tree-test tree-long tree-profile tree-sweep
tree-store: build/tree/store.so
build/tree/store.so: tools/tree_store.cpp
	mkdir -p $(@D)
	$(CXX) -std=c++17 -Wall -Wextra -Werror -O3 -fPIC -shared $< -o $@.tmp
	mv $@.tmp $@
tree-guard: build/tree-guard/guard.so
build/tree-guard/guard.so: $(GUARD_RTL) $(SOURCES) test/guard.cpp test/guard_top.v
	mkdir -p build
	verilator -cc --exe --build -j 2 -Wall -Wno-DECLFILENAME -Wno-UNUSEDPARAM -Ifpga -DWAFER_TREE_BOOT -CFLAGS "-fPIC" \
	  -LDFLAGS "-shared" --Mdir build/tree-guard --top-module guard_top \
	  $(SOURCES) fpga/wafer_guard.v test/guard_top.v $(abspath test/guard.cpp) -o guard.so
tree-lint:
	verilator --lint-only -Wall -Wno-UNUSEDPARAM -DWAFER_TREE_BOOT -Ifpga fpga/wafer_guard.v
	iverilog -g2005 -Wall -DWAFER_TREE_BOOT -Ifpga -tnull fpga/wafer_guard.v
	python3 formal/compiler/check.py
tree-test: tree-lint sim tree-store tree-guard boot-checker
	PYTHONPATH=tools:board python3 test/tree_test.py TreeProfile TreePins -v
tree-long: tree-lint tree-store tree-guard boot-checker
	PYTHONPATH=tools:board python3 test/tree_test.py TreeLong -v
tree-profile: tree-store boot-checker
	PYTHONPATH=tools:board python3 test/tree_test.py TreeProfile -v
tree-sweep: tree-lint tree-store boot-checker
	test -d "$(CORE)"
	PYTHONPATH=tools:test python3 formal/corpus/tree_profile.py "$(CORE)"

.PHONY: tree-spec tree-gate-spec
tree-spec: sim tree-lint tree-store boot-checker
	test -d "$(CORE)"
	PYTHONPATH=tools python3 test/spec.py --jobs "$(WG_JOBS)" --tree-profile "$(CORE)"
tree-gate-spec: gate-sim tree-lint tree-store boot-checker
	test -d "$(CORE)"
	PYTHONPATH=tools python3 test/spec.py --jobs "$(WG_JOBS)" --tree-profile --gates "$(CORE)"

.PHONY: tree-station tree-station-test tree-station-long tree-station-sweep rocq-tree
tree-station: tree-guard
	python3 $(SKY)/rocq/bundle.py --pdk
	$(MAKE) -f formal/Makefile PNL="$(PINNED).v" GDS="$(PINNED).gds" tree-station
tree-station-test: tree-station tree-store tree-lint
	PYTHONPATH=tools:board python3 test/tree_station.py Measure Pins -v
tree-station-long: tree-station tree-lint
	PYTHONPATH=tools:board python3 test/tree_station.py Session -v
tree-station-sweep: tree-station tree-store boot-checker tree-lint
	test -d "$(CORE)"
	PYTHONPATH=tools:test:board python3 formal/corpus/tree_profile.py "$(CORE)" --indexed
rocq-tree:
	python3 $(SKY)/rocq/bundle.py --pdk
	$(MAKE) -f formal/Makefile PNL="$(PINNED).v" GDS="$(PINNED).gds" tree-release-audit
