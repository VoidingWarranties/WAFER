#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Bind a specific route to its source and technology data. Run from the root."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import tempfile
import zipfile

TOP = "tt_um_wasm1_wafer"
ARCHIVED_TOP = "tt_um_wasm1_sable"
HERE = Path(__file__).resolve().parent
ARCHIVE = HERE / "route.zip"
MANIFEST = HERE / "route.json"
OUT = Path("build/rocq/release")
PDK = Path("sky130A/libs.ref/sky130_fd_sc_hd")
LIBRARY = ["lib/sky130_fd_sc_hd__tt_025C_1v80.lib", "gds/sky130_fd_sc_hd.gds",
           "spice/sky130_fd_sc_hd.spice"]
CIRCUIT = ["Hardware.v", "States.v", "Transfer.v", "Integer.v", "Floating.v",
           "Numeric.v", "Decoder.v", "Control.v", "Processor.v", "Extract.v", "emit.ml"]
# The manifest uses the names in the staged Tiny Tapeout project.
SKY = Path("targets/sky27a")
DESIGN = ("info.yaml", "src/config.json", "src/signoff.sdc", "src/pnr.sdc")
INPUTS = [*DESIGN, "src/wafer.v",
          *("formal/rtl/" + f for f in CIRCUIT)]
GDS = f"tt_submission/{TOP}.gds"
POWERED = f"tt_submission/{TOP}.v"
HD = "8afc8346a57fe1ab7934ba5a6056ea8b43078e71"
FLOW = "807bfaed31d85affadfa05e0cbb9f851604e1c59613c98165f0d0262001624a5"
TT = "a329b99ef7e38e8c7953c06e2a02fb94bf67dbdd"


def digest(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def source(name):
    path = SKY / name if name in DESIGN else Path(name)
    require(path.is_file() and not path.is_symlink(), f"missing or unsafe source {path}")
    return path


def submission_files(top):
    """Format 2 keeps the original logical file names and stores three views separately."""
    require(top in (TOP, ARCHIVED_TOP), "wrong top")
    return {f"tt_submission/{top}.{ext}": SKY / folder / f"{top}.{ext}"
            for folder, ext in (("gds", "gds"), ("lef", "lef"), ("gl", "v"))}


def write_package(paths):
    external = submission_files(TOP)
    require(external.keys() <= paths.keys(), "incomplete submission")
    hashes = {}
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        stage = Path(tmp)
        with zipfile.ZipFile(stage / ARCHIVE.name, "w") as z:
            for name, item in sorted(paths.items()):
                data = item if isinstance(item, bytes) else item.read_bytes()
                hashes[name] = hashlib.sha256(data).hexdigest()
                if name in external:
                    (stage / external[name].name).write_bytes(data)
                else:
                    z.writestr(zipfile.ZipInfo(name), data, compress_type=zipfile.ZIP_DEFLATED,
                               compresslevel=9)
        for dest in (*external.values(), ARCHIVE):
            dest.parent.mkdir(parents=True, exist_ok=True)
            (stage / dest.name).replace(dest)
    return hashes


def save(project, reports, pdk):
    run = project / "runs/wokwi"
    sub = project / "tt_submission"
    config = json.loads((run / "resolved.json").read_text())
    require(config["DESIGN_NAME"] == TOP and config["PDK"] == "sky130A", "wrong project")
    require(json.loads((sub / "pdk.json").read_text())["PDK_VERSION"] == HD, "PDK pin")
    for name in (*DESIGN, "src/wafer.v"):
        require(digest(project / name) == digest(source(name)), f"stale source {name}")
    for path, rel in [(GDS, f"gds/{TOP}.gds"), (POWERED, f"pnl/{TOP}.pnl.v"),
                      (f"tt_submission/{TOP}.lef", f"lef/{TOP}.lef")]:
        require(digest(project / path) == digest(run / "final" / rel), f"mismatch for {path}")
    paths = {str(p.relative_to(project)): p for p in sub.rglob("*") if p.is_file()}
    for pattern in ["final/nl/*.v", "final/sdc/*.sdc", "final/sdf/*/*.sdf",
                    "final/klayout_gds/*.gds", "*-openroad-stapostpnr/*/checks.rpt"]:
        matches = sorted(run.glob(pattern))
        require(matches, f"missing {pattern}")
        for p in matches:
            rel = str(p.relative_to(run)).removeprefix("final/")
            paths["layout/" + rel] = p
    paths["layout/final-metrics.json"] = run / "final/metrics.json"
    paths["layout/resolved.json"] = run / "resolved.json"
    for p in sorted(run.glob("*-openroad-stapostpnr/*/checks.rpt")):
        log = p.with_name("sta-inputs.log")
        src = log if log.exists() else p.with_name("sta.log")
        with src.open("rb") as stream:
            paths["layout/" + str(log.relative_to(run))] = stream.read(32768)
    paths["layout/config_merged.json"] = project / "src/config_merged.json"
    for p in reports.rglob("*"):
        if p.is_file():
            paths["reports/" + str(p.relative_to(reports))] = p
    hashes = write_package(paths)
    meta = dict(format=2, top=TOP, source_commit=json.loads((sub / "commit_id.json").read_text())["commit"],
                librelane_config_sha256=FLOW, open_pdks=HD, tt_support_tools=TT,
                inputs={p: digest(source(p)) for p in INPUTS},
                pdk={str(PDK / f): digest(pdk / PDK / f) for f in LIBRARY},
                archive=digest(ARCHIVE), files=hashes)
    MANIFEST.write_text(json.dumps(meta, sort_keys=True, indent=2) + "\n")


def verify_design(meta):
    """Check original route inputs byte for byte, allowing only the project rename."""
    require(meta["format"] == 2 and meta["top"] in (TOP, ARCHIVED_TOP), "wrong release")
    inputs = meta["inputs"]
    for path in INPUTS:
        data = source(path).read_bytes()
        if meta["top"] == ARCHIVED_TOP:
            # The old module name is part of the GDS and powered netlist.
            # Reconstruct the pre-rename source, never modify either physical input.
            require(b"Sable" not in data and ARCHIVED_TOP.encode() not in data
                    and b"sable.v" not in data, f"stale design name in {path}")
            data = data.replace(b"WAFER", b"Sable").replace(TOP.encode(), ARCHIVED_TOP.encode())
            data = data.replace(b"wafer.v", b"sable.v")
            path = path.replace("wafer.v", "sable.v")
        require(hashlib.sha256(data).hexdigest() == inputs.get(path), f"changed design input {path}")
    require(len(inputs) == len(INPUTS), "source inventory")


def proof_files(meta):
    return tuple(f"tt_submission/{meta['top']}.{suffix}" for suffix in ("gds", "v"))


def verify_package(meta):
    """Check the entire split package, independently of any staged build outputs."""
    require(meta["format"] == 2, "wrong package format")
    require(digest(ARCHIVE) == meta["archive"], "wrong route archive")
    external = submission_files(meta["top"])
    files = meta["files"]
    require(external.keys() <= files.keys(), "incomplete submission manifest")
    for name, path in external.items():
        require(path.is_file() and not path.is_symlink(), f"missing or unsafe submission {path}")
        require(digest(path) == files[name], f"changed submission {path}")
    with zipfile.ZipFile(ARCHIVE) as z:
        require(sorted(z.namelist()) == sorted(files.keys() - external.keys()),
                "missing, unexpected or duplicate member")
        for name in z.namelist():
            with z.open(name) as src:
                require(hashlib.file_digest(src, "sha256").hexdigest() == files[name],
                        f"wrong content {name}")
    return external


def extract(meta, full):
    external = verify_package(meta)
    with zipfile.ZipFile(ARCHIVE) as z:
        for name, expected in meta["files"].items():
            path = OUT / name
            require(OUT.resolve() in path.resolve().parents and ".." not in Path(name).parts
                    and not path.is_symlink(),
                    f"unsafe path {name}")
            if not full and name not in proof_files(meta):
                continue
            if path.exists():
                require(digest(path) == expected, f"changed file {path}")
                continue
            path.parent.mkdir(parents=True, exist_ok=True)
            stream = external[name].open("rb") if name in external else z.open(name)
            with stream as src, tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as dst:
                shutil.copyfileobj(src, dst)
            tmp = Path(dst.name)
            try:
                require(digest(tmp) == expected, f"wrong content {name}")
                tmp.replace(path)
            finally:
                tmp.unlink(missing_ok=True)
    if full:
        # Let the same STA scripts use the single archived copy of each SPEF.
        for corner in ["min", "nom", "max"]:
            name = f"{meta['top']}.{corner}.spef"
            file = OUT / "tt_submission" / name
            staged = OUT / "layout/spef" / corner / name
            staged.parent.mkdir(parents=True, exist_ok=True)
            if not staged.exists():
                os.link(file, staged)
            require(digest(file) == digest(staged), "SPEF copy changed")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--full", action="store_true", help="also extract secondary views and reports")
    ap.add_argument("--pdk", action="store_true", help="check all three PDK proof inputs")
    ap.add_argument("--save", nargs=2, type=Path, metavar=("PROJECT", "REPORTS"),
                    help="maintainer operation to replace the pinned route after review")
    args = ap.parse_args()
    pdk = Path(os.environ["PDK_ROOT"]) if args.pdk or args.save else None
    if args.save:
        save(*args.save, pdk)
    meta = json.loads(MANIFEST.read_text())
    verify_design(meta)
    require(set(meta["pdk"]) == {str(PDK / f) for f in LIBRARY}, "PDK inventory")
    if args.pdk:
        for name, expected in meta["pdk"].items():
            require(digest(pdk / name) == expected, f"changed technology input {name}")
    extract(meta, args.full)
    for name in proof_files(meta):
        print(meta["files"][name], OUT / name)


if __name__ == "__main__":
    main()
