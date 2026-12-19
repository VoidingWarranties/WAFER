# MicroPython demonstration

This is a slow clock-stepped backing store for a **small closed module**.
It uses the Tiny Tapeout MicroPython firmware's DemoBoard interface. Tested
against the RTL with a simulated board. Actual silicon and board electrical
behavior have not been tested.

1. Power down before changing connections. Disconnect any other drivers on
   ui and uio. Set the input switches off. Use the demo board's normal
   logic levels and the firmware/shuttle index for your chip.
2. Copy `sable_board.py` and `sable_image.py` to the board. At the REPL,
   with the board object named `tt`, use the following after the project
   has a shuttle slot.

```python
from ttboard.mode import RPMode
from sable_board import run
from sable_image import IMAGE

tt.mode = RPMode.ASIC_RP_CONTROL
tt.shuttle.tt_um_wasm1_sable.enable()
print(run(tt, IMAGE))   # 120
```

The driver stops PWM, drives uio[1:0] only, supplies reset clocks, steps the
project clock and services the byte protocol. It releases the bidirectional
pins when done. Each call makes a fresh instance. Increase the cycle limit
with `run(tt, IMAGE, limit=500000)` for longer examples. Memory, metadata and
both stacks are Python dictionaries and must fit in the microcontroller's
heap. A dedicated synchronous controller is needed for high clock rates.

## Check every opcode on a new chip

After trying factorial, copy `sable_check.py` and `sable.bin` to the same
board. Use binary transfer for the 93,699-byte file. Keep the project
selected and the mode and wiring from step 2. Run at the REPL with
`sable.bin` in the current directory.

```python
from sable_check import check
print(check(tt))   # 31233
```

The check replays a fixed sequence from flash. It supplies the bus inputs
and compares `uio[7:2]` and `uo[7:0]` on **every clock**, including stalls
and idle cycles. The first program returns 42 at clock 31,138. After four
reset clocks, the second deliberately executes `unreachable` and halts
with trap 1 at clock 31,233. Together they execute all 172 Wasm 1.0 opcodes.
An exception reports the first mismatching clock and both pairs of output
bytes in hexadecimal. This is a slow functional check. It cannot establish
maximum clock frequency or diagnose the cause of a mismatch.

Each three-byte sample stores expected uio[7:2] with active reset in bit 1
and READY in bit 0, then the input byte and expected output byte. FAULT
stays low. `make trace` regenerates the vectors from the RTL, compares them
to the checked-in file, and verifies that a changed expected bit is caught
on the correct clock. `make replay` and `make gates` use the same vectors.
When intentionally revising the program or its timing, regenerate the file
with `PYTHONPATH=tools:board python3 test/sweep.py --update-board` after
`make sim` and review the clock counts.

The [Rocq proof](../formal/theories/BoardImage.v) under `make rocq-board`
checks this file against the digital model of the archived layout. The
board samples outputs after each rising edge. The formal gate trace
samples them before each edge, so its proof discards the initial sample
and appends a final observation with arbitrary next inputs. The processor
writes 42 into slot zero in the final transfer of the first run. Its halt
byte on that run is 0. The [opcode index](../docs/opcodes.md) links the
fetch monitor and the proofs of the individual operations.

## Run another module

To generate an image on the development machine with WABT installed, run
these commands from the repository root.

```sh
mkdir -p build
wat2wasm examples/factorial.wat -o build/factorial.wasm
python3 tools/image.py build/factorial.wasm fac 5 > board/sable_image.py
```

Arguments and results are integers containing the bits of a Wasm value.
Use a trusted image. The generated file is Python source. The full
`tools/sable.py` host additionally supports imported functions and objects.
