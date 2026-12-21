# SPDX-License-Identifier: Apache-2.0
"""Optional Unix MicroPython test of the board firmware via Verilator."""
import ffi
import sys
sys.path.append("board")
from wafer_board import run
from wafer_image import IMAGE
from wafer_check import check


class Port:
    value = 0


class Demo:
    def __init__(self):
        self.ui_in, self.uo_out = Port(), Port()
        self.uio_in, self.uio_out, self.uio_oe_pico = Port(), Port(), Port()
        self.lib = ffi.open("build/rtl/libwafer.so")
        self.top = self.lib.func("p", "new_project", "")()
        self.step = self.lib.func("i", "step_project", "piii")
        self.cycles = 0

    def clock_project_stop(self):
        pass

    def reset_project(self, active):
        self.reset = int(active)

    def clock_project_once(self):
        assert self.uio_oe_pico.value == 3
        v = self.step(self.top, self.reset, self.ui_in.value, self.uio_in.value)
        self.uo_out.value = v & 255
        self.uio_out.value = v >> 8
        self.cycles += 1

    def close(self):
        self.lib.func("v", "free_project", "p")(self.top)


tt = Demo()
try:
    result = run(tt, IMAGE)
    assert tt.uio_oe_pico.value == 0
    assert result == 120
    print("PASS 5! =", result, "in", tt.cycles, "clocks")
    samples = check(tt, "board/wafer.bin")
    assert samples == 31233
    assert tt.uio_oe_pico.value == 0
    print("PASS board pin check in", samples, "clocks")
finally:
    tt.close()
