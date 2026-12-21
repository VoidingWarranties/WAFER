# SPDX-License-Identifier: Apache-2.0
"""Tiny Tapeout MicroPython demo. The host steps clk once per bus beat."""
class Target:
    def __init__(self, code, records, memory):
        self.code = code
        self.records = records
        self.memory = memory
        self.phase = 0

    def respond(self, flags, tx):
        # Called with the clock stopped, before its next rising edge.
        if not flags & 4:
            return 0
        phase = self.phase
        if bool(flags & 8) != (phase == 0):
            raise ValueError("lost header")
        rx = 0
        if phase == 0:
            self.space = tx & 15
            self.size = 1 + ((tx >> 4) & 7)
            self.wr = tx & 128
            self.addr = self.value = 0
        elif phase < 5:
            self.addr |= tx << (8 * (phase-1))
        else:
            i = phase - 5
            tag, addr = self.space, self.addr
            if self.wr:
                self.value |= tx << (8*i)
                if i == self.size-1:
                    if tag == 4:
                        for j in range(self.size):
                            self.memory[addr+j] = (self.value >> (8*j)) & 255
                    elif tag == 0:
                        self.records[0, 1] = (self.records[0, 1] & 0xffffffff00000000) | self.value
                    else:
                        self.records[tag, addr] = self.value
            elif tag == 1:
                rx = self.code[addr+i]
            elif tag == 4:
                rx = self.memory.get(addr+i, 0)
            else:
                v = self.records.get((tag, addr), 0xffffffff) if tag == 8 else self.records[tag, addr]
                rx = (v >> (8*i)) & 255
        self.phase = 0 if phase == self.size+4 else phase+1
        return rx


def run(tt, image, limit=100000):
    # First select tt_um_wasm1_wafer with the board in ASIC_RP_CONTROL.
    code, initial, data, start, args, returns = image
    records = initial.copy()
    target = Target(code, records, data.copy())
    tt.clock_project_stop()
    tt.uio_oe_pico.value = 0
    tt.ui_in.value = 0
    tt.uio_in.value = 0
    tt.uio_oe_pico.value = 3
    try:
        for entry in ([start, None] if start is not None else [None]):
            tt.reset_project(True)
            for _ in range(4):
                tt.clock_project_once()
            if entry is None:
                records[0, 0] = initial[0, 0]
                for i in args:
                    records[2, i] = args[i]
            else:
                records[0, 0] = (initial[0, 0] & 0xffffffff00000000) | entry
            tt.uio_in.value = 1
            tt.reset_project(False)
            for _ in range(limit):
                flags, tx = int(tt.uio_out.value), int(tt.uo_out.value)
                if flags & 32:
                    if tx:
                        raise RuntimeError("Wasm trap %d" % tx)
                    break
                tt.ui_in.value = target.respond(flags, tx)
                tt.clock_project_once()
            else:
                raise RuntimeError("cycle limit")
        if returns:
            return records[2, 0]
    finally:
        tt.uio_in.value = 0
        tt.uio_oe_pico.value = 0
