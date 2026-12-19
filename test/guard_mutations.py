"""Require real, reset-reachable counterexamples for guard regressions."""
# SPDX-License-Identifier: Apache-2.0
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

cases = [
    ("snapshot overlap", "!(writing && protected_input)", "1'b1"),
    ("early write", "writing ? idx == last", "writing ? idx <= last"),
    ("address order", "{tx,address[31:8]}", "{address[23:0],tx}"),
    ("boot mailbox", "10: allowed = !boot_bank && wide", "10: allowed = wide"),
    ("lost reset", "mode <= cold_n ? following : IDLE", "mode <= following"),
    ("start bypass", "has_start ? WITH_START : COMMIT", "COMMIT"),
    ("lost fetch", "fetching <= fetch", "fetching <= 0"),
    ("stale input", "ack && !error && payload && !writing ?", "payload && !writing ?"),
    ("stall advance", "end else if (ack) begin", "end else if (offer) begin"),
]
build = Path("build/guard-negative")
build.mkdir(exist_ok=True, parents=True)
rtl = Path("fpga/sable_guard.v").read_text()
ys = Path("test/guard.ys").read_text().split("sat -seq")[0]
with TemporaryDirectory(dir=build) as tmp:
    verilog = Path(tmp) / "mutant.v"
    for i, (label, old, new) in enumerate(cases):
        if rtl.count(old) != 1:
            raise SystemExit(f"missing unique mutation for {label}")
        verilog.write_text(rtl.replace(old, new))
        script = ys.replace("fpga/sable_guard.v", str(verilog))
        script += "sat -seq 20 -set-at 1 cold_n 0 -prove-asserts -falsify"
        log = build / f"{i}.log"
        subprocess.run(["yosys", "-ql", str(log), "-p", script], check=True)
        if "model found: FAIL" not in log.read_text():
            raise SystemExit(f"missing witness for {label}")
        print("Guard counterexample for", label, flush=True)
