#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the IHP release record. Only a fresh replay checks the proof terms."""
import argparse
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

from replay import CELLS, DIGESTS, GDS, GL, HERE, LIB, PDK, ROOT, SPICE, inputs, sha

sys.path.insert(0, str(ROOT))
from formal.release.evidence import WAFER, name_of

INDEX = "evidence.json"
ARCHIVE = "evidence.tar.xz"
ASSUMPTIONS = {
    "routed": ("gates/axioms.txt", 9),
    "device": ("devices/axioms.txt", 14),
    "cell": ("layout/cell-axioms.txt", 17),
    "layout": ("layout/axioms.txt", 17),
    "silicon": ("layout/silicon-axioms.txt", 1),
    "metal": ("layout/assumptions.txt", 58),
    **{k: ("corpus/assumptions.txt", count) for k, count in {
        "tree": 39, "tree-system": 92, "tree-runner": 65, "panel": 57, "witness": 15,
        "hosted": 67, "board": 99, "wafer": 8,
    }.items()},
}
REQUIRED = set(WAFER) | set("""
IhpRelease.wafer IhpRouting.registers IhpRouting.reset_connection IhpReset.driver IhpReset.inactive
IhpReset.missing IhpVias.shapes IhpLibrary.masters Silicon.macro ExactInstance.submitted_bytes
ExactInstance.bytes PowerInstance.edge GateInstance.agreement GateInstance.existence
DeviceInstance.deck_and_devices CellLibrary.technology Switch.bias_ok
DeviceFaults.lost_clock DeviceFaults.lost_data DeviceFaults.lost_clear DeviceFaults.stuck_on
Faults.submission Faults.header Faults.duplicate
""".split())
FAULTS = (
    "NAND2 width change rejected by device matcher",
    "interior rejected by assembly (master identity)",
    "template rejected by assembly (via masters)",
    "pin rejected by assembly (pins=false)",
    "names rejected by forest (short)",
    "via rejected by forest (open)",
    "bridge rejected by forest (short)",
)
FILES = {"inputs.json", "replay.log", "wafer-replay.log", "bindings.json", "equiv.json"} | {
    f"{k}-assumptions.log" for k in ASSUMPTIONS
}
POWERED = "f678e550031fa565a6cf319031908fc967519ba1ec4a4b374eab432fc0ea82d4"
MASTERS = "96c64765f04d7f41d2c855c1a520efa7d2558ab92708cedb105fa6f65be39809"


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def encode(data):
    return (json.dumps(data, sort_keys=True, indent=2) + "\n").encode()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def bindings(build):
    """Independently read back the 7-octet words actually used by the elaborator."""
    result = {"rtl": sha(build / "wafer.v"), "reference": sha(build / "source.aig")}
    for module, folder, label, extent in [
        ("GdsChip", "geometry", "chip", None),
        ("GdsCells", "geometry", "pdk", None),
        ("IhpOriginal", "geometry", "original", None),
        ("PowerData", "equiv", "submission", "gl_extent"),
        ("PowerData", "equiv", "bytes", "extent"),
        ("DeviceData", "devices", "spice", "extent"),
    ]:
        lines = (build / "WAFER" / (module + ".v")).read_text().splitlines()
        if extent:
            prefix = f"Definition {extent} := "
        else:
            prefix = "Definition unlabelled := BlockFile.pack ["
        [line] = [s for s in lines if s.startswith(prefix)]
        size = int(line.rsplit(" ", 1)[1].removesuffix("%uint63."))
        names = [f"{label}_block{i}" for i in range((size + 114687) // 114688)]
        parts = "[" + ";".join(names) + "]"
        expected = (f"Definition {label} := BlockData.join {parts}." if extent
                    else f"{prefix[:-1]}{parts} {size}%uint63.")
        require(expected in lines and size > 0, f"unexpected block list for {label}")
        raw = bytearray()
        for i, name in enumerate(names):
            rel = f"{folder}/{name}.bin"
            require(f'WAFERWords {name} "build/rocq/{rel}".' in lines, f"missing {name}")
            data = (build / rel).read_bytes()
            n = min(16384, (size + 6) // 7 - i * 16384)
            require(len(data) == 8*n and not any(data[7::8]), f"bad packing of {name}")
            chunk = bytearray(data)
            del chunk[7::8]
            raw.extend(chunk)
        require(not any(raw[size:]), f"bad padding for {label}")
        result[label] = digest(raw[:size])
    return result


def validate(blobs):
    require(blobs.keys() == FILES, "unexpected evidence members")
    inventory = inputs()
    old = json.loads(blobs["inputs.json"])
    stale = [p for p in inventory.keys() | old.keys() if inventory.get(p) != old.get(p)]
    require(not stale, f"rebuild IHP proof after changes to {sorted(stale)}")
    gate = json.loads(blobs["equiv.json"])
    bound = json.loads(blobs["bindings.json"])
    require(bound == {
        "chip": inventory[str(GDS)], "pdk": MASTERS, "spice": DIGESTS[SPICE],
        "original": DIGESTS[CELLS],
        "submission": inventory[str(GL)], "bytes": POWERED, "rtl": inventory["src/wafer.v"],
        "reference": gate["reference"],
    }, "proof byte streams differ from the release inputs")
    require(gate["submission"] == bound["submission"] and gate["netlist"] == POWERED
            and gate["liberty"] == DIGESTS[LIB] and gate["flops"] == 619,
            "gate proof targets different inputs")
    log = blobs["replay.log"].decode().splitlines()
    for message in FAULTS:
        require(message in log, f"missing fault check {message}")
    kernel = blobs["wafer-replay.log"]
    require(kernel.rstrip().endswith(b"\nModules were successfully checked"),
            "incomplete kernel replay")
    missing = {f"  checking cst:{name_of(t)}".encode() for t in REQUIRED}
    for line in io.BytesIO(kernel):
        missing.discard(line.rstrip())
    require(not missing, f"missing declarations {sorted(missing)}")
    with tempfile.TemporaryDirectory() as tmp:
        report = Path(tmp) / "assumptions.log"
        for key, (manifest, count) in ASSUMPTIONS.items():
            report.write_bytes(blobs[key + "-assumptions.log"])
            subprocess.run([sys.executable, ROOT / "formal/scripts/assumptions.py",
                            ROOT / "formal" / manifest, report, str(count)], check=True,
                           stdout=subprocess.DEVNULL)
    return {
        "release": "wafer-ihp27a-1",
        "inputs": len(inventory), "pdk": PDK, "bound_files": bound,
        "gate_equivalence": gate, "declarations": sorted(REQUIRED),
        "assumption_reports": {k: n for k, (_, n) in ASSUMPTIONS.items()},
        "members": {k: digest(v) for k, v in blobs.items()},
    }


def record(work):
    build = work / "build/rocq"
    blobs = {name: (work / name).read_bytes() for name in ("inputs.json", "replay.log")}
    blobs.update({f"{k}-assumptions.log": (build / f"{k}-assumptions.log").read_bytes()
                  for k in ASSUMPTIONS})
    blobs["wafer-replay.log"] = (build / "wafer-replay.log").read_bytes()
    blobs["equiv.json"] = (build / "equiv/inputs.json").read_bytes()
    blobs["bindings.json"] = encode(bindings(build))
    manifest = validate(blobs)
    dest = work / "record"
    dest.mkdir(exist_ok=True)
    with tarfile.open(dest / ARCHIVE, "w:xz") as bundle:
        for name, data in sorted(blobs.items()):
            member = tarfile.TarInfo(name)
            member.size = len(data)
            bundle.addfile(member, io.BytesIO(data))
    manifest["archive"] = sha(dest / ARCHIVE)
    (dest / INDEX).write_bytes(encode(manifest))
    return dest


def read_archive(dest):
    archive = dest / ARCHIVE
    manifest = json.loads((dest / INDEX).read_bytes())
    require(sha(archive) == manifest["archive"], "changed evidence archive")
    blobs = {}
    with tarfile.open(archive, "r|xz") as bundle:
        for member in bundle:
            name = member.name
            limit = 64 if name == "wafer-replay.log" else 8
            require(name in FILES and name not in blobs and member.isfile()
                    and 0 < member.size <= limit*1024**2, f"invalid evidence member {name}")
            blobs[name] = bundle.extractfile(member).read()
    return manifest, blobs


def verify(dest):
    manifest, blobs = read_archive(dest)
    require(manifest == dict(validate(blobs), archive=sha(dest / ARCHIVE)), "changed evidence manifest")
    print(f"IHP 27a record matches {manifest['inputs']} inputs, {len(REQUIRED)} kernel declarations, "
          f"{sum(manifest['assumption_reports'].values())} theorem reports and {len(FAULTS)} fault checks")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", metavar="TREE", type=Path, help="package a new, completed clean replay")
    args = parser.parse_args()
    verify(record(args.record) if args.record else HERE)
