# SPDX-License-Identifier: Apache-2.0
"""Compare a Tiny Tapeout build with the packaged route, except for dates."""
import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).parents[1] / "test"))
from rebuild import digest  # pylint: disable=wrong-import-position

LAYOUT = {".gds", ".oas", ".lef", ".spef", ".v"}


def digests(folder):
    return {p.name: digest(p) for p in folder.iterdir() if p.suffix in LAYOUT}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("packaged", type=Path)
    args = parser.parse_args()
    build, packaged = digests(args.build), digests(args.packaged)
    if not any(name.endswith(".gds") for name in packaged):
        raise SystemExit(f"No GDS in {args.packaged}")
    different = sorted(name for name in build.keys() | packaged.keys()
                       if build.get(name) != packaged.get(name))
    if different:
        raise SystemExit("The proof does not cover this build. Different or missing: "
                         + ", ".join(different))
    print(f"PASS all {len(build)} layout files match the packaged route after removing dates")


if __name__ == "__main__":
    main()
