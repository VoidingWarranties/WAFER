// SPDX-License-Identifier: Apache-2.0
// Compile from the repository root with "make guide" and Typst 0.13.1.
#let ink = rgb("#142f46")
#let teal = rgb("#006b73")
#let sub = rgb("#405b70")
#let rule = rgb("#bdced6")
#let fade = rgb("#edf6f6")
#let stripe = rgb("#f1f5f8")
#let sans = ("Open Sans", "DejaVu Sans")
#let mono = "DejaVu Sans Mono"
#let small(body) = text(size: 9.35pt, fill: sub, body)
#let label(body, color: teal) = text(size: 8.8pt, fill: color, weight: "bold", tracking: 0.9pt, body)
#let title(body) = block(above: 0pt, below: 10pt)[
  #text(size: 25pt, weight: "bold", tracking: -0.6pt, fill: ink, body)
]
#let h(body) = block(above: 13pt, below: 7pt)[
  #text(fill: teal, size: 14pt, weight: "bold", body)
]
#let line() = std.line(length: 100%, stroke: 0.65pt + rule)
#let note(body) = block(fill: fade, width: 100%, above: 9pt, below: 8pt,
  stroke: (left: 2.4pt + teal), inset: (x: 11pt, y: 8pt), body)
#let cmd(body) = block(width: 100%, fill: ink, inset: (x: 11pt, y: 9pt),
  above: 6pt, below: 7pt)[
  #set text(fill: white, font: mono, size: 9.7pt)
  #set par(leading: 4.5pt)
  #body
]
#let rows(cols, alignments, ..cells) = block(above: 6pt, below: 7pt)[
  #set text(size: 9.65pt)
  #set par(leading: 4.3pt)
  #show table.cell.where(y: 0): it => text(fill: white, weight: "bold", it)
  #table(
    columns: cols, align: alignments,
    inset: (x: 7pt, y: 5.65pt), stroke: none,
    fill: (x, y) => if y == 0 { ink } else if calc.odd(y) { stripe } else { white },
    ..cells.pos(),
  )
  #v(-5.5pt)
  #line()
]
#set document(title: "Sable • WebAssembly 1.0 core for Tiny Tapeout", author: "Sable contributors", date: none)
#set text(font: sans, size: 10.6pt, fill: ink, lang: "en", hyphenate: false)
#show raw: set text(font: mono, size: 9.3pt)
#set par(leading: 5.1pt, spacing: 8pt, justify: false)
#set page(paper: "a4", margin: (x: 44pt, top: 56pt, bottom: 50pt),
  header: context [
    #label[SABLE]
    #box(width: 8pt)[] #small[Hardware integration and verification]
    #std.h(1fr)
    #small[#("0" + str(counter(page).get().first()))   /   06]
    #v(4pt)
    #line()
  ],
  footer: [
    #line()
    #v(2pt)
    #small[`tt_um_wasm1_sable`] #std.h(1fr) #small[SKY130A   •   Kôika layout   •   cc85494]
  ],
)

#text(weight: "bold", size: 35pt, tracking: -1pt)[Sable]
#std.h(6pt)
#text(fill: teal, weight: "semibold", size: 19pt)[WebAssembly 1.0 core]
#v(4pt)
#text(size: 12pt)[A Kôika stack machine for 3 × 4 Tiny Tapeout tiles at 10 MHz.]
#v(12pt)
#grid(columns: (224pt, 1fr), column-gutter: 18pt,
  [
    #image("wiring.png", width: 100%, alt: "Routing of the Sable processor in the checked SKY130 GDS")
    #v(4pt)
    #small[Candidate GDS  ·  508.76 × 511.36 µm]
  ],
  [
    #label[ON THE CHIP]
    #v(4pt)
    The core executes all 172 Wasm 1.0 opcodes, including integer and floating-point arithmetic. It can run a Wasm loader before fetching the original guest instructions.
    #v(6pt)
    #label[OFF THE CHIP]
    #v(4pt)
    A synchronous controller supplies code, stacks, globals, table entries and linear memory. It protects the loader’s workspace, installs the instance and handles imports.
    #v(6pt)
    #label[THE AREA TRADEOFF]
    #v(4pt)
    Three 64-bit working registers and a 65-bit adder serve both integer and floating-point operations. The core transfers one byte per accepted bus beat.
  ])
#note[*The chip needs a backing store.* The FPGA demo runs a prepared, closed module. For untrusted binaries, see the evaluator and its external storage service on page 4.]
#h[Run the HDL]
From the source directory, use GNU Make and Icarus Verilog. The ROM and test vectors are checked in. The first command runs factorial with the external store. The second checks every opcode and finishes with a deliberate trap.
#cmd[`make demo-hdl` #linebreak() `make replay-hdl`]
#small[Expect 10! = 3,628,800 with status 0 and a 31,233-clock pin replay with all 172 opcodes.]
#h[Prepared module performance]
#rows((1fr, 68pt, 92pt, 87pt), (left, right, right, right),
  [Program], [Fetches], [Ready high], [FPGA store],
  [10! in i64], [129], [8,628], [12,426],
  [Length of (3, 4) in f64], [24], [1,990], [135,415],
  [CRC-32 over nine bytes, compiled from C], [1,652], [105,647], [258,102],
)
#small[Both cycle counts include reset and any start function. The FPGA also copies the ROM to RAM and waits one extra cycle for each read byte. At 10 MHz, 12,426 clocks take 1.2426 ms.]
#h[Invoke a function from a Wasm binary]
With Verilator, WABT, Python and a C++ compiler installed, build the pin simulator and call the `fac` export. The argument 6 returns 720.
#cmd[`make sim` #linebreak() `wat2wasm examples/factorial.wat -o build/factorial.wasm` #linebreak() `python3 tools/run.py build/factorial.wasm fac 6`]
#pagebreak()

#title[Pins and bus timing]
Select the project before reset. Drive `ui[7:0]` and only bits 0 and 1 of `uio`. All transfers are synchronous to the rising edge of `clk`. The output-enable mask is fixed at `0xfc`.
#rows((110pt, 66pt, 1fr), (left, left, left),
  [Chip port], [Direction], [Meaning],
  [`clk` · `rst_n` · `ena`], [Input], [Clock, synchronous active-low reset and project select.],
  [`ui_in[7:0]`], [Input], [Read data byte from the store.],
  [`uo_out[7:0]`], [Output], [Header, address or write data. Status code when halted.],
  [`uio[0]` · `uio[1]`], [Input], [READY accepts the beat. FAULT on an accepted beat traps.],
  [`uio[2]` · `uio[3]`], [Output], [VALID offers a beat. FIRST marks the header.],
  [`uio[4]` · `uio[5]`], [Output], [READ requests a payload byte. HALT marks completion.],
  [`uio[6]` · `uio[7]`], [Output], [TRAP signals an error. FETCH marks an opcode header.],
)
#h[Timing with wait states]
#image("boot.svg", width: 100%, alt: "Boot record zero. Header 70 is accepted at edge seven. Four address bytes and eight read bytes follow, with waits.")
#small[Edge 5 is the first edge after four reset clocks. The store accepts the header on edge 7 and delivers eight bytes on edges 15 through 26. The entry function and table length are both 1. The store inserts eight wait cycles.]
#h[One transaction at a time]
*Header.* Bit 7 selects a write. Bits 6–4 encode the byte count minus one. Bits 3–0 select an address space on page 3. Four address bytes follow, then the payload. Both use little-endian order.
#v(2pt)
*Handshake.* Transfer only when VALID and READY are high. A stall preserves the request. Buffer writes until the final payload beat succeeds. Reset discards a partial transaction.
#v(2pt)
*Example.* To store `0xabcd` at memory offset `0x1234`, the core sends `94 34 12 00 00 cd ab`. The header selects a two-byte write to space 4.
#v(4pt)
#note[*First check.* Hold READY and FAULT low. Assert reset for four rising edges, release it and step once. The header should stay at `0x70` with VALID and FIRST high. Drive READY and FAULT high for one edge to check that HALT and TRAP assert with status 10. Reset again before executing code.]
#small[For a slow host, stop the clock low between steps. Keep every input stable across the sampling edge. A free-running clock requires a synchronous controller.]
#h[Demo board check]
With the project selected and the input switches off, follow `board/README.md` to run the MicroPython driver. The supplied board image computes 5! and returns 120. The separate `sable.bin` test checks the pins on every clock, including stalls and the final trap.
#pagebreak()

#title[Backing store reference]
Keep these spaces separate. Addresses are 32-bit record indices except for code and linear memory, which use byte offsets. Most records hold 64 bits. Zero the upper half of 32-bit numeric values. Floating-point values travel as IEEE 754 bit patterns.
#h[Header tags]
#rows((35pt, 80pt, 1fr), (center, left, left),
  [Hex], [Space], [Record contents, low bits first],
  [`0`], [Boot], [Index 0 holds entry function and table size. Index 1 holds current and maximum pages. Each field is 32 bits.],
  [`1`], [Code], [Validated Wasm binary, read at the original byte PC.],
  [`2`], [Values], [Arguments, locals, operands and the final result.],
  [`3`], [Control], [Private call frames and structured branch labels.],
  [`4`], [Memory], [Linear memory. Support unaligned 1, 2, 4 and 8-byte accesses.],
  [`5`], [Globals], [Initial values and updates from mutable global writes.],
  [`6`], [Functions], [Entry PC (32 bits), parameter count (16), extra locals (15) and result count (1). PC zero selects an import.],
  [`7`], [Types], [32-bit canonical signature ID by module type index.],
  [`8`], [Table], [Function index and signature ID, 32 bits each. An empty slot has function index `0xffffffff`.],
  [`9`], [Blocks], [Indexed by opcode PC. First byte after end, then first byte after else or the matching end opcode PC.],
  [`a`], [Host], [Indexed by function. Argument start and exclusive end occupy the low two 16-bit fields. Read back the reply.],
)
#small[Give two signatures the same ID exactly when their parameter and result types match. Check all segment bounds before changing any imported memory or table.]
#h[Invocation]
#grid(columns: (1fr, 1fr), column-gutter: 20pt,
  [
    *1   Prepare the instance* \
    Validate and link the binary. Install the globals, data, table and metadata. Run the optional start function once before invoking an export.
    #v(3pt)
    *2   Enter an export* \
    Set boot record 0 and copy the arguments to consecutive value slots starting at 0. Pulse reset to start. Leave globals and memory intact.
  ],
  [
    *3   Service transfers* \
    Each page is 64 KiB. The page count needs 17 bits at the 4 GiB limit. A write to boot record 1 updates the low word. Newly visible bytes must read as zero.
    #v(3pt)
    *4   Inspect HALT* \
    Status 0 means success. For a one-result function, read value slot 0. A trap suppresses the result. Completed side effects remain visible.
  ],
)
#h[Halt status on uo, decimal]
#rows((27pt, 1fr, 27pt, 1fr), (center, left, center, left),
  [ID], [Outcome], [ID], [Outcome],
  [1], [Unreachable executed], [6], [Missing or null table entry],
  [2], [Division or remainder by zero], [7], [Indirect call type mismatch],
  [3], [Signed division overflow], [8], [Instruction or encoding fault],
  [4], [Invalid float-to-integer conversion], [9], [Stack exhaustion or error],
  [5], [Memory out of bounds], [10], [External bus or host fault],
)
#small[See `docs/bus.md` for the frame fields. The core supports 65,535 live value slots and 32,767 control slots. The loader’s verdict is separate from the processor’s halt status.]
#pagebreak()

#title[From guest bytes to a running instance]
#let flowbox(n, title, details) = block(width: 100%, height: 78pt, inset: 9pt,
  fill: if calc.odd(n) { fade } else { stripe })[
  #label[0#n   #title]
  #v(3pt)
  #text(size: 9.2pt)[#details]
]
#grid(columns: (1fr, 1fr, 1fr, 1fr), column-gutter: 5pt,
  flowbox(1, [SEAL], [Freeze the binary and import catalog. Isolate the workspace.]),
  flowbox(2, [CHECK], [Run the Wasm loader on the core. Stage the records privately.]),
  flowbox(3, [COMMIT], [Install the instance. Revoke access to the loader.]),
  flowbox(4, [START], [Run the optional start once. Publish exports on success.]),
)
#h[Choose the entry path]
#rows((106pt, 1fr, 110pt), (left, left, left),
  [Path], [Who checks the binary?], [Evidence],
  [Verified evaluator], [The core runs `eval.wasm` with a private pair store and the fixed program `prepare.rom`.], [Proof for arbitrary inputs within bounds],
  [C loader], [The core runs `prepare.wasm`. Use `--checked-boot` to check its receipt before publishing effects.], [Certificates for individual runs],
  [Direct entry], [A trusted producer supplies the entire validated image, including segments, types and block targets.], [Execution proof given a valid image],
)
The 308-byte evaluator calls `sable.store` to read, test and construct pairs and manipulate a return stack. The 22,178-pair program implements the decoder, type checker, linker and image builder. The controller checks the proposed rows against the frozen bytes.
#h[Handle failures by phase]
*Before commit.* A normal evaluator halt can carry a refusal. Read its decision before launching a guest. Keep malformed input, invalid types, missing bindings and segment errors separate from a bad catalog or insufficient space. Discard incomplete staging.

*After commit.* A trapping start hides the exports. Its writes to shared objects may survive. On success, invoke one export at a time. Use private contexts for other instances and keep shared objects at their original addresses.

#note[*Capacity.* The binary and import catalog can each occupy 1 MiB. The evaluator uses up to 8,388,608 slots per bank and stages up to 65,536 six-word rows. Reserve extra host memory for indexing and collection.]
#h[Budgeting the 39-byte addition example]
#rows((1fr, 110pt, 93pt, 103pt), (left, right, right, right),
  [Phase], [Active clocks], [At 10 MHz], [Pin simulator],
  [Evaluator boot], [1,429,500,402], [142.95 s], [1,429,500,403],
  [C loader boot], [470,822], [47.08 ms], [470,823],
  [Guest call returning 42], [286], [28.6 µs], [287],
)
#small[Active counts include the terminal sample. The unstalled simulator in `test/pins.cpp` uses two reset edges and stops as soon as HALT is visible, giving one additional clock per invocation. A separate controller can add waits and handoff clocks.]
#h[Try the evaluator]
The storage model counts 2,030,540 operations. The last command simulates every RTL clock and can take much longer than the model.
#cmd[`make sim tree-store` #linebreak() `wat2wasm formal/pilot/add.wat -o build/add.wasm` #linebreak() `python3 tools/treeboot.py build/add.wasm` #linebreak() `python3 tools/run.py --tree-boot build/add.wasm add`]
#pagebreak()

#title[Physical implementation]
#grid(columns: (1fr, 1fr), column-gutter: 20pt,
  [
    #label[SKY130A   /   12 TILES]
    #v(4pt)
    The layout contains 619 flip-flops and 14,227 placed cells excluding fill and taps. Signals use up to metal 4. The clock period is 100 ns.
  ],
  [
    #label[CORE POWER ESTIMATE]
    #v(4pt)
    At 1.8 V and 25 °C, OpenSTA estimated 0.756 mW with the board replay at 10 MHz. This excludes the pads, external storage and board.
  ],
)
#h[Extracted timing margins at 10 MHz]
#rows((58pt, 1fr, 91pt, 91pt, 75pt), (left, left, right, right, right),
  [Wire RC], [Cell model], [Setup slack], [Hold slack], [Violations],
  [Min], [Fast · −40 °C · 1.95 V], [76.5029 ns], [*0.0730 ns*], [0],
  [Min], [Typical · 25 °C · 1.80 V], [74.7224 ns], [0.2769 ns], [0],
  [Min], [Slow · 100 °C · 1.60 V], [69.5676 ns], [0.7773 ns], [0],
  [Nominal], [Fast · −40 °C · 1.95 V], [76.3968 ns], [0.0747 ns], [0],
  [Nominal], [Typical · 25 °C · 1.80 V], [74.5643 ns], [0.2793 ns], [0],
  [Nominal], [Slow · 100 °C · 1.60 V], [69.1313 ns], [0.7876 ns], [0],
  [Max], [Fast · −40 °C · 1.95 V], [76.2946 ns], [0.0767 ns], [0],
  [Max], [Typical · 25 °C · 1.80 V], [74.4184 ns], [0.2822 ns], [0],
  [Max], [Slow · 100 °C · 1.60 V], [*68.6625 ns*], [0.8003 ns], [0],
)
#small[Bold entries mark the smallest margins. Violations count transition, load and fanout errors at the signoff limits. The highest fanout of ten reaches the limit. The placement target was eight.]
#note[*At the macro boundary*, budget at least 9.692 ns for input setup and 1.906 ns for hold. Output arrivals span 1.232 to 10.381 ns after the launching edge. Include skew, mux, pads, traces and controller delays when budgeting the complete system.]
#h[Independent physical checks]
#rows((105pt, 1fr), (left, left),
  [Check], [Observation],
  [Layout rules], [All 19 applicable Tiny Tapeout prechecks passed locally. OpenROAD found no routing or antenna violations. Magic DRC and Netgen LVS passed.],
  [Export], [Magic and KLayout agreed on all 69 pin rectangles. The only polygon difference was the documented 81/14 marker.],
  [Delays], [The 31,233-clock board trace passed with all nine sets of extracted delays. Clock arrivals ranged from 752 to 2,669 ps.],
  [Connectivity], [The Rocq checker covered 1,989,487 rectangles on 50,713 instances, including fill and taps. It rejected an open and a short on modified layouts.],
)
#h[Layout comparison]
The hand-written reference used 641 flip-flops. Mapped area fell from 96,349.91 to 95,128.736 µm². Routed wire length rose from 754.614 to 783.097 mm. Both macros use the same outline. Only the Kôika route is covered by the release theorem.
#h[Before submission]
Confirm the author in `info.yaml`, the module name, the shuttle template and a 3 × 4 slot. Run the official workflows on the intended revision. The synthesis input is `src/sable.v`. A new layout requires new signoff and proof inputs.
#v(2pt)
#small[The candidate has no reserved shuttle slot. No tests on fabricated silicon have taken place.]
#pagebreak()

#title[What the proof covers]
#label[RELEASE THEOREM   /   SableRelease.sable]
#v(4pt)
From reset, the proof connects a frozen candidate and import catalog to observations on a digital model of the packaged GDS. It covers refusal, handoff, a possible start, host calls, completed requests and finite prefixes. Progress requires service. A guest may loop forever.
#h[Follow the evidence]
#rows((100pt, 1fr), (left, left),
  [Layer], [Checked relation],
  [Guest and boot], [Original instruction bytes and machine states refine the reviewed WasmCert v1.0 semantics. Boot runs on the same core as guest code.],
  [Scheduled rules], [Kôika relates the typed actions to their compiled circuit. The external controller has its own storage and firewall proofs.],
  [Powered netlist], [SMTCoq checks resolution steps for all next-state and output bits. Sampled reset relates the 619 flip-flops to 623 logical state bits.],
  [Layout], [Hierarchical checks bind the exact GDS, cell identities, ports and contact paths to the powered connections.],
  [Devices], [A switch model uses the extracted transistors, resistors and protection diode. Clock phases and settling conditions constrain the samples.],
)
#h[Reproduce the checks]
Run these separately from the project root. The first needs Python 3.11 or later. The second adds KLayout. The third needs the pinned Coq 8.18 switch and SKY130 PDK described in `formal/README.md` and `formal/release/README.md`.
#cmd[`make release-evidence` #linebreak() `make release-signoff` #linebreak() `make rocq-sable JOBS=1`]
#small[The first command matches the recorded results and source digests. The third regenerates the certificates, checks the assumptions and replays the kernel proofs. This clean run used 3.65 CPU hours. The largest child reached 4.10 GiB of resident memory.]
#h[Independent tests]
The WG 1.0 suite has 19,270 commands in 73 scripts, including 430 text-only commands. RTL and gate reports cover all 172 opcodes. The evaluator profile accelerates preparation in the full suite. Separate proofs check the boot clocks and guest sessions for frozen import catalogs.
#rows((1fr, 1fr, 1fr, 1fr, 1fr), (left, left, left, left, left),
  [Admitted], [Malformed], [Invalid], [Link failure], [Segment failure],
  [782], [661], [989], [63], [32],
)
#small[All 2,527 preparations fit the evaluator profile. Admission precedes the start function. A guest that passes preparation can still trap.]
#note[*Trust boundary.* Review the WasmCert numeric corrections, binary grammar, kernel assumptions and binding to the delivered files. A real system also depends on the storage service, host behavior, isolation and electrical conditions. FPGA mapping, analog behavior, shuttle integration and manufacturing remain separate.]
#small[For exact statements and counts see `formal/release/theorem.md` and `docs/results.md`.]
#v(6pt)
#link("https://github.com/VoidingWarranties/formal-wasm-asic/tree/sable-verification")[#text(fill: teal, weight: "semibold")[VoidingWarranties/formal-wasm-asic  ·  sable-verification]]
