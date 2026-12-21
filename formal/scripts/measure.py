#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Run a WAFER make target once and measure wall time, CPU time and peak child RSS."""
import argparse
import datetime
import json
from pathlib import Path
import resource
import subprocess
import sys
import time


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("targets", nargs="+", help="make targets and variable assignments")
    args = parser.parse_args()
    command = ["make", "-s", *args.targets]
    args.report.parent.mkdir(parents=True, exist_ok=True)
    start = time.monotonic()
    now = datetime.datetime.now(datetime.timezone.utc)
    with args.report.open("x") as report:
        rc = subprocess.run(command).returncode
        stats = resource.getrusage(resource.RUSAGE_CHILDREN)
        # Linux reports the largest individual descendant in KiB. macOS uses bytes.
        scale = 1 if sys.platform == "darwin" else 1024
        result = dict(command=command, start=now.isoformat(timespec="seconds"),
                      elapsed_seconds=round(time.monotonic() - start, 3),
                      user_seconds=round(stats.ru_utime, 3), system_seconds=round(stats.ru_stime, 3),
                      peak_child_bytes=scale * stats.ru_maxrss, status=rc)
        json.dump(result, report, indent=2)
        report.write("\n")
    return rc


if __name__ == "__main__":
    sys.exit(main())
