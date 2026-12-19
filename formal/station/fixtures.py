#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Bind hosted proof inputs to the raw modules and catalogs on the pins."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import tempfile

from generate import vector
from station_host import alias_catalog, hosted


def check(name, catalog, clocks, out):
    count, records = catalog()
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "guest.wasm"
        subprocess.run(["wat2wasm", f"examples/{name}.wat", "-o", path], check=True)
        code = path.read_bytes()
    definition = (f"  Definition {name} := RapidBoot.Input\n"
                  f"    {vector(code)} {count}\n"
                  f"    {vector(records)} {clocks} 1.\n")
    if definition not in Path("formal/theories/EchoEdges.v").read_text():
        raise ValueError(f"the literal certificate does not cover {name}")
    if out:
        out.mkdir(parents=True, exist_ok=True)
        (out / f"{name}.wasm").write_bytes(code)
        (out / f"{name}.catalog").write_bytes(records)
    print(name, hashlib.sha256(code).hexdigest(), count, hashlib.sha256(records).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    options = parser.parse_args()
    check("aliases", alias_catalog, 1825451, options.out)
    check("hosted", hosted, 2912033, options.out)
