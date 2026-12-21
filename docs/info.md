## How it works

WAFER (Wasm ASIC Formal Equivalence and Refinement) fetches and executes all 172 WebAssembly 1.0 opcodes. It supports
i32, i64, f32 and f64 values, structured control, calls, linear memory and
traps. It has no post-1.0 instructions.

The host supplies code, stacks, metadata, up to 4 GiB of memory and any
imported functions. It can supply a validated image or run a fixed Wasm
loader on the chip before starting the guest. The chip decodes the
original bytes and computes the results. Multiply, divide and
floating-point arithmetic take multiple cycles.

The clock is synchronous. Reset is active low. During a transaction, uio[2]
is valid, uio[3] identifies the header, uio[4] requests a read byte and
uio[7] marks an opcode header. The host drives uio[0] high when ready and
uio[1] low unless reporting a fault. Each accepted rising edge transfers
one byte. The header contains a write bit, three bits for byte count minus
one, and a four-bit address space. Four address bytes and then the payload
follow, least significant byte first. The core sends bytes on uo and
receives read bytes on ui. See docs/bus.md in the project for record formats.

## How to test

Select the project before applying reset. With the project clock stopped,
drive uio[0] and uio[1] low, assert reset for four rising edges and release
it. Step the clock once. The first request should show 0x70 on uo, with
uio[3] and uio[2] high. It remains there until the host asserts ready.
For a quick fault test, drive both ready and fault high for one rising
edge. The core halts with uio[6] and uio[5] high and status 10 on uo.

For an execution test, use the supplied board/wafer_board.py and
board/wafer_image.py with the demo board in ASIC_RP_CONTROL mode. Run
the example that computes 5 factorial. Successful completion sets uio[5]
high with uio[6] low and uo equal to zero. The result in external value
slot zero should be 120. Reset to begin another invocation.

## External hardware

Use the Tiny Tapeout demo board microcontroller for single-stepping or a
synchronous FPGA or memory controller for continuous operation. Only the
host drives ui and uio[1:0]. Leave the other bidirectional pins as inputs
on the host and disconnect other drivers. The core waits for storage on
every instruction and cannot run from just the input switches.


### Demo board session

Copy wafer_board.py and wafer_image.py from the board directory to the
demo board. With the project available in the shuttle index and the input
switches off, enter the following at the MicroPython prompt.

```python
from ttboard.demoboard import DemoBoard
from ttboard.mode import RPMode
from wafer_board import run
from wafer_image import IMAGE
tt = DemoBoard.get()
tt.mode = RPMode.ASIC_RP_CONTROL
tt.shuttle.tt_um_wasm1_wafer.enable()
print(run(tt, IMAGE))
```

The driver stops the automatic clock, steps the design, answers storage
requests and prints 120. It releases the bidirectional pins afterward.
The demo uses a small sparse memory image. Larger programs need a host
with enough storage for the live module and stacks.

To check every opcode, also copy wafer_check.py and wafer.bin to the
board. Run `from wafer_check import check` then `print(check(tt))`. The
check compares all output pins to a recorded trace and returns 31233
when every clock matches. The final trap is intentional.
