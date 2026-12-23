#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Build the IHP theorem in a fresh tree, isolated from the SKY130 proof."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import tempfile
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
TARGET = HERE.parent.relative_to(ROOT)
TOP = "tt_um_wasm1_wafer"
GDS = TARGET / "gds" / f"{TOP}.gds"
GL = TARGET / "gl" / f"{TOP}.v"
PDK = "e73adb4045731ddec21634146d536380057f6a26"
STD = Path("ihp-sg13cmos5l/libs.ref/sg13cmos5l_stdcell")
LIB = STD / "lib/sg13cmos5l_stdcell_typ_1p20V_25C.lib"
SPICE = STD / "spice/sg13cmos5l_stdcell.spice"
CELLS = STD / "gds/sg13cmos5l_stdcell.gds"
DIGESTS = {
    LIB: "34163f3e7de9f854afac57332ba06f1739b78e7ac35660a8a5ddd39c570124ad",
    SPICE: "7dd7f87104bf1c539be47a7dc2510166bc82e060fc0139d97d8617cdf8f4c5da",
    CELLS: "038cfdf31cd31589dd5129e0f2c9bce6b5efa9f3d278408fa8f5f69cf07cb53b",
}


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def sources():
    roots = ["formal", "boot", "fpga", "board", "tools", "src/wafer.v", "docs/opcodes.md"]
    names = subprocess.check_output(["git", "ls-files", "-z", "--", *roots], cwd=ROOT)
    for name in names.decode().split("\0"):
        if not name or (name.endswith(".md") and name != "docs/opcodes.md"):
            continue
        if name.startswith("formal/release/") and name not in {
                "formal/release/board.py", "formal/release/opcodes.py", "formal/release/assumptions.txt"}:
            continue
        yield Path(name)
    yield GDS
    yield GL


def port():
    for folder in ("gates", "layout", "theories"):
        for src in sorted((HERE / "port" / folder).iterdir()):
            if src.is_file() and src.suffix in {".v", ".py", ".json", ".gz"}:
                yield src.relative_to(ROOT)


def inputs():
    paths = [*sources(), *port(), TARGET / "rocq/replay.py", TARGET / "rocq/technology.patch"]
    return {str(name): sha(ROOT / name) for name in sorted(paths)}


def copy(src, dest):
    if src.is_symlink() or not src.is_file():
        raise ValueError(f"missing or unsafe proof input {src}")
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy(src, dest)


def prepare(work):
    inventory = inputs()
    for path in sources():
        copy(ROOT / path, work / path)
    # No index or user checkout is modified. This uses the same zero-context
    # patch format as formal/patches. Check the preimage and result per file.
    patch = HERE / "technology.patch"
    changes = {}
    for line in patch.read_text().splitlines():
        if line.startswith("diff --git "):
            _, _, a, b = line.split()
            if a[2:] != b[2:] or not a.startswith("a/formal/") or a[2:] not in inventory:
                raise ValueError(f"unexpected patch path {a}")
            path = a[2:]
        elif line.startswith("index "):
            changes[path] = line.split()[1].split("..")
    if not changes:
        raise ValueError("empty technology patch")
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(work.parent))
    for index in (0, 1):
        hashes = subprocess.check_output(["git", "hash-object", "--no-filters", *changes],
                                         cwd=work, env=env, text=True)
        for path, digest in zip(changes, hashes.splitlines(), strict=True):
            if digest != changes[path][index]:
                raise ValueError(f"technology patch mismatch at {path}")
        if index == 0:
            subprocess.run(["git", "apply", "--no-index", "--unidiff-zero", "--whitespace=error",
                            patch], cwd=work, env=env, check=True)
    for path in port():
        dest = path.relative_to(TARGET / "rocq/port")
        copy(ROOT / path, work / "formal" / dest)
    (work / "inputs.json").write_text(json.dumps(inventory, indent=2, sort_keys=True) + "\n")


def technology(work):
    local = os.environ.get("PDK_ROOT")
    root = Path(local).resolve() if local else work / "pdk"
    for name, expected in DIGESTS.items():
        path = root / name
        if not local:
            path.parent.mkdir(parents=True, exist_ok=True)
            url = f"https://raw.githubusercontent.com/IHP-GmbH/IHP-Open-PDK/{PDK}/{name}"
            with urlopen(url, timeout=90) as source:
                path.write_bytes(source.read())
        if not path.is_file() or sha(path) != expected:
            raise ValueError(f"missing or unexpected IHP technology file {path}")
    return root


def run(work, jobs):
    root = technology(work)
    env = dict(os.environ, PDK_ROOT=str(root))
    for key in ("WAFER_DEPS", "CADICAL", "MAKEFLAGS", "MFLAGS", "MAKEOVERRIDES"):
        env.pop(key, None)
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    if 0 <= soft < 256 * 1024**2:
        resource.setrlimit(resource.RLIMIT_STACK, (256 * 1024**2, hard))
    # Fetch and verify all three trees before any parallel sub-makes.
    commands = [
        ["formal/scripts/dependencies.sh", "gates"],
        ["make", "-f", "formal/Makefile", f"-j{jobs}", f"JOBS={max(1, jobs // 2)}",
         "wafer-audit"],
    ]
    with (work / "replay.log").open("wb") as log:
        for args in commands:
            with subprocess.Popen(args, cwd=work, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT) as child:
                for line in child.stdout:
                    log.write(line)
                    print(line.decode(errors="replace"), end="", flush=True)
                if child.wait():
                    raise SystemExit(f"proof build failed, see {work}/replay.log")
    subprocess.run([sys.executable, HERE / "evidence.py", "--record", work], check=True)
    print(f"Kernel replay and byte checks complete, see {work}/record", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", "--jobs", type=int, default=4)
    parser.add_argument("--stage-only", action="store_true", help="only reconstruct the proof tree")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("expected a positive job count")
    build = ROOT / "build"
    build.mkdir(exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="ihp27a-", dir=build))
    print(f"Proof tree {work}", flush=True)
    prepare(work)
    if not args.stage_only:
        run(work, args.jobs)
