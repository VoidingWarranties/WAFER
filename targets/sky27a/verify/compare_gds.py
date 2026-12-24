# SPDX-License-Identifier: Apache-2.0
"""Compare a SKY 27a submission with the reviewed route, including the OASIS view."""
import argparse
import hashlib
import json
from pathlib import Path

from rebuild import TOP, digest

LAYOUT = {".gds", ".oas", ".lef", ".spef", ".v"}
EXPECTED = {f"{TOP}.{ext}" for ext in ("gds", "oas", "lef", "v", "min.spef", "nom.spef", "max.spef")}


def files(folder):
    found = {p.name for p in folder.iterdir() if p.suffix in LAYOUT}
    if found != EXPECTED:
        raise ValueError(f"Unexpected or missing layout files in {folder}: {sorted(found ^ EXPECTED)}")


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def compare(build, packaged, *, custom):
    files(build)
    files(packaged)
    if custom:
        # custom_gds copies six files and runs strm2oas on the proven GDS.
        # Check copied files down to the timestamps, then compare the masks.
        names = EXPECTED - {f"{TOP}.oas"}
        checksum = sha
    else:
        # A fresh LibreLane run changes GDS and SPEF dates.
        names, checksum = EXPECTED, digest
    different = sorted(n for n in names if checksum(build / n) != checksum(packaged / n))
    if different:
        raise ValueError("The proof does not cover this build. Different: " + ", ".join(different))
    if custom:
        from layout import verify
        verify(build, custom=True)
        print("PASS GDS, LEF, powered netlist and three SPEFs match byte for byte")
    else:
        print("PASS all seven layout files match the packaged route after removing dates")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("packaged", type=Path)
    parser.add_argument("--custom", action="store_true", help="check the custom_gds artifact")
    parser.add_argument("--commit", required=True)
    args = parser.parse_args()
    if json.loads((args.build / "commit_id.json").read_text())["commit"] != args.commit:
        raise ValueError("Wrong submission commit")
    if json.loads((args.build / "pdk.json").read_text())["PDK"] != "sky130A":
        raise ValueError("Wrong submission technology")
    compare(args.build, args.packaged, custom=args.custom)


if __name__ == "__main__":
    main()
