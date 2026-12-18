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
