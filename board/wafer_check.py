# SPDX-License-Identifier: Apache-2.0
"""Compare a selected WAFER chip with the all-opcode pin trace, a clock at a time."""


def check(tt, path="wafer.bin"):
    """Run with the demo board in ASIC_RP_CONTROL and all other drivers off."""
    sample = bytearray(3)
    reset = None
    # Store the trace on flash. Only one three-byte sample lives in RAM.
    with open(path, "rb") as stream:
        tt.clock_project_stop()
        tt.uio_oe_pico.value = 0
        tt.ui_in.value = 0
        tt.uio_in.value = 0
        tt.uio_oe_pico.value = 3
        try:
            for i in range(31233):
                if stream.readinto(sample) != 3:
                    raise ValueError("short pin trace at clock %d" % (i+1))
                control, rx, expected = sample
                # The low bits of uio are inputs on the ASIC. In the file
                # these two spare bits encode active reset and READY.
                if reset != bool(control & 2):
                    reset = bool(control & 2)
                    tt.reset_project(reset)
                tt.ui_in.value = rx
                tt.uio_in.value = control & 1
                tt.clock_project_once()
                flags = int(tt.uio_out.value) & 0xfc
                tx = int(tt.uo_out.value)
                if flags != (control & 0xfc) or tx != expected:
                    raise RuntimeError(
                        "clock %d expected uio/uo %02x/%02x got %02x/%02x" %
                        (i+1, control & 0xfc, expected, flags, tx))
            if stream.read(1):
                raise ValueError("long pin trace")
            return i+1
        finally:
            tt.ui_in.value = 0
            tt.uio_in.value = 0
            tt.uio_oe_pico.value = 0
