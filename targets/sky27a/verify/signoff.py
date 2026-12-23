#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the WAFER macro's final LibreLane reports, locally or from an archive."""
import argparse
from itertools import product
import json
import math
from pathlib import Path
import re

CORNERS = tuple(rc + "_" + pvt for rc, pvt in product(
    ("min", "nom", "max"), ("ff_n40C_1v95", "tt_025C_1v80", "ss_100C_1v60")))
LIMITS = {"CLOCK_PERIOD": 100, "MAX_TRANSITION_CONSTRAINT": 0.75,
          "MAX_CAPACITANCE_CONSTRAINT": 0.2, "MAX_FANOUT_CONSTRAINT": 10}
ZERO = ("route__drc_errors", "magic__drc_error__count", "design__lvs_error__count",
        "route__antenna_violation__count", "design__critical_disconnected_pin__count",
        "timing__setup_vio__count", "timing__hold_vio__count",
        "timing__unannotated_net_filtered__count")


def read_inputs(folder):
    # The archive contains just this opening section of the multi-MiB log.
    log = folder / "sta.log"
    if not log.is_file():
        log = folder / "sta-inputs.log"
    with log.open() as stream:
        return stream.read(32768).split("%OL_CREATE_REPORT", 1)[0]


def check(root):
    cfg = json.loads((root / "resolved.json").read_text())
    metrics = root / "final/metrics.json"
    if not metrics.exists():
        metrics = root / "final-metrics.json"
    stats = json.loads(metrics.read_text())
    sta, = root.glob("*-openroad-stapostpnr")
    errors = []
    if sorted(cfg["STA_CORNERS"]) != sorted(CORNERS):
        errors.append("expected three cell corners crossed with three RC extractions")
    for key, limit in LIMITS.items():
        if not 0 < float(cfg[key]) <= limit:
            errors.append(f"{key}={cfg[key]}, expected at most {limit}")
    for key in ZERO:
        if stats[key] != 0:
            errors.append(f"{key}={stats[key]}, expected zero")

    print("Corner              Setup ns   Hold ns   Slew   Cap  Fanout")
    for name in CORNERS:
        folder = sta / name
        header = read_inputs(folder)
        rc, pvt = name.split("_", 1)
        sdc = Path(cfg.get("SIGNOFF_SDC_FILE") or cfg["FALLBACK_SDC"]).name
        for prefix, suffix in [("Reading cell library", f"__{pvt}.lib"),
                               ("Reading design constraints", "/" + sdc),
                               ("Reading top-level design parasitics", f".{rc}.spef")]:
            if not any(line.startswith(prefix) and suffix in line for line in header.splitlines()):
                errors.append(f"{name} cannot confirm {suffix} in STA inputs")

        slack = [float(stats[f"timing__{key}__ws__corner:{name}"])
                 for key in ("setup", "hold")]
        if any(not math.isfinite(s) or s < 0 for s in slack):
            errors.append(f"{name} timing slack {slack}")
        text = (folder / "checks.rpt").read_text()
        violations = []
        for kind in ("slew", "cap", "fanout"):
            count, = re.findall(rf"^max {kind} violation count (\d+)\s*$", text, re.MULTILINE)
            violations.append(int(count))
            if int(count):
                errors.append(f"{name} {count} {kind} violations")
        print(f"{name:19} {slack[0]:8.4f} {slack[1]:9.4f} "
              f"{violations[0]:6} {violations[1]:5} {violations[2]:7}")
    if errors:
        raise ValueError("\n".join(errors))
    print("PASS routing, Magic DRC, LVS, antenna, connectivity and nine timing corners")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, nargs="?", default=Path("runs/wokwi"),
                        help="LibreLane run directory or extracted verification/layout directory")
    try:
        check(parser.parse_args().directory)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        parser.exit(1, f"Signoff check failed\n{exc}\n")
