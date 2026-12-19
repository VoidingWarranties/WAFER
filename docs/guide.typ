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
#set document(title: "Sable • WebAssembly 1.0 core for Tiny Tapeout", author: "Sable contributors")
#set text(font: sans, size: 10.6pt, fill: ink, lang: "en", hyphenate: false)
#show raw: set text(font: mono, size: 9.3pt)
#set par(leading: 5.1pt, spacing: 8pt, justify: false)
#set page(paper: "a4", margin: (x: 44pt, top: 56pt, bottom: 50pt),
  header: context [
    #label[SABLE]
    #box(width: 8pt)[] #small[Hardware integration guide]
    #std.h(1fr)
    #small[#("0" + str(counter(page).get().first()))   /   04]
    #v(4pt)
    #line()
  ],
  footer: [
    #line()
    #v(2pt)
    #small[`tt_um_wasm1_sable`] #std.h(1fr) #small[SKY130A   •   Local design review   •   eaa9956]
  ],
)

#text(weight: "bold", size: 35pt, tracking: -1pt)[Sable]
#std.h(6pt)
#text(fill: teal, weight: "semibold", size: 19pt)[WebAssembly 1.0 core]
#v(4pt)
#text(size: 12pt)[A Verilog stack machine for 3 × 4 Tiny Tapeout tiles at 10 MHz.]
#v(12pt)
#grid(columns: (224pt, 1fr), column-gutter: 18pt,
  [
    #image("layout.png", width: 100%, alt: "Routed Sable macro, rendered from the final GDS")
    #v(4pt)
    #small[Final GDS  ·  508.76 × 511.36 µm]
  ],
  [
    #label[ON THE CHIP]
    #v(4pt)
    The core fetches the original Wasm bytes and executes all 172 Core 1.0 opcodes. It handles branches, calls, bounds checks, traps, i32, i64, f32 and f64. There are no extension opcodes.
    #v(6pt)
    #label[OFF THE CHIP]
    #v(4pt)
    A loader validates and instantiates each module. It builds the block map and resolves imports. A synchronous external store supplies code, stacks, globals, table entries and linear memory.
    #v(6pt)
    #label[THE AREA TRADEOFF]
    #v(4pt)
    Three 64-bit working registers and a 65-bit adder serve both integer and floating-point operations. The core transfers one byte per accepted bus beat.
  ])
#note[*The chip needs a backing store.* Use the supplied FPGA controller for closed modules or single-step a small image with the demo board microcontroller.]
#h[Run the HDL]
From the source directory, use GNU Make and Icarus Verilog. The ROM and test vectors are checked in. The first command runs factorial with the external store. The second checks every opcode and finishes with a deliberate trap.
#cmd[`make demo-hdl` #linebreak() `make replay-hdl`]
#small[Expect 10! = 3,628,800 with status 0 and a 31,233-clock pin replay with all 172 opcodes.]
#h[Example workloads]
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
Select the project before reset. Drive `ui[7:0]` and only bits 0 and 1 of uio. All transfers are synchronous to the rising edge of `clk`. The output-enable mask is fixed at `0xfc`.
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
#small[See `docs/bus.md` for the exact frame fields. The hardware supports 65,535 live value slots and 32,767 live control slots. Use trusted, validated store images.]
#pagebreak()

#title[Physical verification]
#grid(columns: (1fr, 1fr), column-gutter: 20pt,
  [
    #label[SKY130A   /   12 TILES]
    #v(4pt)
    The macro uses 641 flip-flops and 13,985 cells excluding fill and taps. It routes through met4. The design has one clock with a 100 ns period.
  ],
  [
    #label[CORE POWER ESTIMATE]
    #v(4pt)
    OpenSTA estimates 0.758 mW at 1.8 V and 25 °C with all-opcode replay activity at 10 MHz. This estimate excludes pads, external storage and board power.
  ],
)
#h[Extracted timing margins at 10 MHz]
#rows((58pt, 1fr, 91pt, 91pt, 75pt), (left, left, right, right, right),
  [Wire RC], [Cell model], [Setup slack], [Hold slack], [Violations],
  [Min], [Fast · −40 °C · 1.95 V], [77.1683 ns], [*0.0566 ns*], [0],
  [Min], [Typical · 25 °C · 1.80 V], [75.8094 ns], [0.2347 ns], [0],
  [Min], [Slow · 100 °C · 1.60 V], [66.6905 ns], [0.6970 ns], [0],
  [Nominal], [Fast · −40 °C · 1.95 V], [77.0927 ns], [0.0580 ns], [0],
  [Nominal], [Typical · 25 °C · 1.80 V], [75.6974 ns], [0.2382 ns], [0],
  [Nominal], [Slow · 100 °C · 1.60 V], [66.2159 ns], [0.7029 ns], [0],
  [Max], [Fast · −40 °C · 1.95 V], [77.0099 ns], [0.0596 ns], [0],
  [Max], [Typical · 25 °C · 1.80 V], [75.5792 ns], [0.2434 ns], [0],
  [Max], [Slow · 100 °C · 1.60 V], [*65.7200 ns*], [0.7117 ns], [0],
)
#small[Bold entries show the smallest margins. The last column counts transition, load and fanout violations at each corner. The final signoff limits are 0.75 ns, 0.2 pF or the stricter library limit, and 10 loads.]
#note[*At the macro boundary*, allow at least 9.511 ns for input setup and 1.616 ns for hold. The predicted output window is 1.150 to 7.885 ns after the launching edge. Account for clock skew, the shuttle multiplexer, pads, traces and controller timing in the complete system.]
#h[Local checks]
#rows((112pt, 1fr), (left, left),
  [Check], [Result],
  [Core 1.0 suite], [RTL and routed logic each passed 19,270 commands across 73 files with the loader. All 172 opcodes ran. The 84 other first bytes trapped.],
  [Routed logic], [All 24 output bits matched on 741,217,063 clocks. ABC proved equivalence for those outputs and 641 next-state bits.],
  [Delay simulation], [The 31,233-clock pin trace passed at all nine delay corners.],
  [Stack bounds], [Both RTL and gate simulations returned 42 with each stack at full capacity. One extra slot triggered status 9.],
  [Fabrication rules], [All 19 Tiny Tapeout prechecks passed. Routing, antenna, Magic DRC and Netgen LVS finished with zero errors.],
  [Export check], [Magic and KLayout agreed on the wiring and devices. The only polygon difference was the expected marker on 81/14.],
  [Rebuild], [A clean build reproduced all 18 compared files after excluding timestamps, including the GDS and timing data.],
)
#h[Before submission]
Set the author in `info.yaml` and confirm the module name and a 3 × 4 slot on the target shuttle. Run the official GDS, precheck, gate and documentation workflows on the revision to submit. Keep the four source files and both SDC files together in `src/`.
#v(2pt)
#small[These are local design and simulation results. Shuttle reservation and testing on physical hardware are pending.]
