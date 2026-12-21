#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Measure the external interface at all nine routed SKY130 timing corners."""
import csv
from itertools import product
import os
from pathlib import Path
import re
import subprocess


TOP = os.environ.get("ROUTE_TOP", "tt_um_wasm1_wafer")
OUT = Path("build/io")
PVT = ("tt_025C_1v80", "ss_100C_1v60", "ff_n40C_1v95")
RC = ("nom", "min", "max")
INPUTS = ["rst_n", "uio_in[0]", "uio_in[1]"] + [f"ui_in[{n}]" for n in range(8)]
OUTPUTS = [f"uio_out[{n}]" for n in range(2, 8)] + [f"uo_out[{n}]" for n in range(8)]


def report(nl, sdc, spef, lib, name):
    script = OUT / "report.tcl"
    paths = dict(NETLIST=nl, CONSTRAINTS=sdc, RC_FILE=spef, LIBERTY=lib)
    for p in paths.values():
        if not p.is_file():
            raise FileNotFoundError(p)
    with script.open("w") as f:
        print("read_liberty $::env(LIBERTY)", file=f)
        print("read_verilog $::env(NETLIST)", file=f)
        print("link_design", TOP, file=f)
        print("read_sdc $::env(CONSTRAINTS)", file=f)
        print("read_spef $::env(RC_FILE)", file=f)
        print("report_parasitic_annotation", file=f)
        print("report_check_types -max_slew -max_cap -max_fanout -digits 6", file=f)
        for pin, delay in product(INPUTS + OUTPUTS, ["min", "max"]):
            direction = "-from" if pin in INPUTS else "-to"
            print(f"puts {{PIN {pin} {delay}}}", file=f)
            print(f"report_checks {direction} [get_ports {{{pin}}}] "
                  f"-path_delay {delay} -digits 6 -format full", file=f)
    log = OUT / (name + ".log")
    with log.open("w") as f:
        subprocess.run([os.environ.get("STA", "sta"), "-no_init", "-no_splash",
                        "-exit", script], env={**os.environ, **paths}, check=True,
                       stdout=f, stderr=subprocess.STDOUT)
    text = log.read_text()
    for line in text.splitlines():
        if "Error:" in line or ("not found" in line and
                not re.search(r"sky130_fd_sc_hd__(tapvpwrvgnd|fill)_\d+", line)):
            raise RuntimeError(f"{log}: {line}")
    return text


def measure(text, period):
    times = {}
    for section in text.split("\nPIN ")[1:]:
        pin, delay = section.splitlines()[0].split()
        slack = float(re.search(r"([-\d.]+)\s+slack \(MET\)", section)[1])
        if pin in INPUTS:
            # Subtract the source delay assumed in the SDC, so times are
            # relative to the active edge, including the modelled driver.
            prefix = r"([-\d.]+)\s+[-\d.]+\s+[\^v] input external delay"
            external = float(re.search(prefix, section)[1])
            time = external - slack if delay == "min" else period - external - slack
        else:
            # The first occurrence is arrival at the output, before the
            # slack subtraction. Do not add any package or board delay.
            time = float(re.search(r"([-\d.]+)\s+data arrival time", section)[1])
        times[pin, delay] = time
    if len(times) != 2 * (len(INPUTS) + len(OUTPUTS)):
        raise ValueError("missing timing paths")
    return times


def electrical(text):
    # OpenSTA reports the least remaining margin, which for capacitance
    # can be a small load on a weak driver. Some builds omit fanout slack.
    rows = []
    for section in re.split(r"^Pin +Limit +", text.split("\nPIN ")[0], flags=re.M)[1:]:
        kind = section.split()[0]
        row = next(line.split() for line in section.splitlines()
                   if "(MET)" in line or "(VIOLATED)" in line)
        pin, limit, measured = row[:3]
        slack = float(row[3]) if len(row) >= 5 else float(limit) - float(measured)
        rows.append((kind, pin, limit, measured, f"{slack:.6f}"))
    if sorted(row[0] for row in rows) != ["Cap", "Fanout", "Slew"]:
        raise ValueError("missing electrical check in OpenSTA report")
    return rows


def main():
    views = Path(os.environ.get("VIEWS", "runs/wokwi/final"))
    libdir = Path(os.environ["PDK_ROOT"]) / "sky130A/libs.ref/sky130_fd_sc_hd/lib"
    nl, sdc = views / f"nl/{TOP}.nl.v", views / f"sdc/{TOP}.sdc"
    period = float(re.search(r"create_clock -name clk -period ([\d.]+)", sdc.read_text())[1])
    OUT.mkdir(parents=True, exist_ok=True)
    results, limits = {}, []
    for rc, model in product(RC, PVT):
        name = f"{rc}_{model}"
        spef, = (views / "spef").glob(f"{rc}*/*.spef")
        lib = libdir / f"sky130_fd_sc_hd__{model}.lib"
        print(name, flush=True)
        text = report(nl, sdc, spef, lib, name)
        results[name] = measure(text, period)
        limits.extend((name, *row) for row in electrical(text))

    with (OUT / "electrical.csv").open("w") as f:
        writer = csv.writer(f)
        writer.writerow(["corner", "check", "pin", "limit", "measured", "slack"])
        writer.writerows(limits)
    for kind in ("Slew", "Cap", "Fanout"):
        worst = min((row for row in limits if row[1] == kind), key=lambda row: float(row[5]))
        print(f"{kind} minimum margin {worst[5]} at {worst[2]} in {worst[0]}")

    with (OUT / "summary.csv").open("w") as f:
        writer = csv.writer(f)
        writer.writerow(["corner", "pin", "setup_ns", "hold_ns", "early_ns", "late_ns"])
        for name, paths in results.items():
            for pin in INPUTS:
                writer.writerow([name, pin, f"{paths[pin,'max']:.6f}", f"{paths[pin,'min']:.6f}", "", ""])
            for pin in OUTPUTS:
                writer.writerow([name, pin, "", "", paths[pin, "min"], paths[pin, "max"]])

    for label, pins, delay, worst in [
        ("Input setup", INPUTS, "max", max), ("Input hold", INPUTS, "min", max),
        ("Earliest output", OUTPUTS, "min", min), ("Latest output", OUTPUTS, "max", max)
    ]:
        value, pin, corner = worst((times[p, delay], p, c)
                                   for c, times in results.items() for p in pins)
        print(f"{label} {value:.6f} ns at {pin} in {corner}")
    print(f"PASS {len(results)} corners, {len(INPUTS)} inputs, {len(OUTPUTS)} outputs")


if __name__ == "__main__":
    main()
