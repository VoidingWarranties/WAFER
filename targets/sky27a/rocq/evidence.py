#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Bind the reviewed inputs to logs from a particular WAFER release.

This checks provenance and internal consistency. The kernel replay in a
fresh checkout is the check of the theorems. Never execute archived data.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from formal.release.evidence import WAFER, name_of
from targets.sky27a.rocq.bundle import DESIGN, SKY, submission_files, verify_design, verify_package

HERE = SKY / "rocq"
CORPUS = Path("formal/corpus")
INDEX = "evidence.json"
ARCHIVE = "evidence.tar.xz"
VERSION = "wafer-1"
# Preserve provenance for logs recorded before the WAFER rename.
HISTORICAL = "sable-2"
RECORDED_INPUT = "a527ee06cb0be4cad739fcbcfc5bb19151b573800eb837ca21bcca9844f9f0b1"
ROOTS = ("Makefile", "src", "boot", "board", "fpga", "examples", "formal",
         "test", "tools", "docs/opcodes.md", SKY)
# The historical input list predates targets/ and the split route package.
# Keep the evidence and all individual design and proof hashes intact.
RELOCATION = HERE / "relocation.json"
MOVED = {**{name: SKY / name for name in DESIGN},
         **{"formal/release/" + name: HERE / name for name in (
             "bundle.py", "evidence.py", "plot.py", "route.json", "route.zip")},
         **{"test/" + name: SKY / "verify" / name for name in (
             "equiv.py", "io_timing.py", "layout.py", "power.tcl", "rebuild.py",
             "release_evidence.py", "sdf.py", "signoff.py", "streamout.py")}}

ASSUMPTIONS = {
    "wafer": 4, "candidate": 6,
    "tree": 39, "tree-system": 92, "tree-runner": 65, "metal": 55, "panel": 57,
    "witness": 15, "board": 99, "hosted": 67, "relay": 44, "profiles": 86, "corpus": 48,
}
REPORTS = ("direct", "direct-gates", "receipt", "receipt-gates", "tree", "tree-gates",
           "station")
# Assertions per sample in each generated-RTL monitor. Keep these independent
# of the scripts so accidentally dropping an assertion invalidates the record.
CORE_SAT = {"protocol": 34, "transfer": 21, "encoding": 20, "control": 46}
NUMERIC_SAT = {"progress": 6, "fast_numeric": 5, "bitops": 9, "muldiv": 27,
               "trunc": 13, "fp_setup": 9, "integral": 3, "fp_steps": 32, "rounding": 4}
SAT = CORE_SAT | NUMERIC_SAT
REQUIRED = ("precheck", "physical", "functional", "regression", "fpga", "gate-spec",
            "tree-pins", "tree-sessions", "mutations", "tools", "resources")
SUCCESS = b"Modules were successfully checked"


def demand(condition, message):
    if not condition:
        raise ValueError(message)


def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def read(path):
    return json.loads(path.read_bytes())


def digest(data):
    return hashlib.sha256(data).hexdigest()


def checksum(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def tracked():
    result = subprocess.check_output(["git", "ls-files", "-z", "--", *ROOTS])
    names = (n.decode() for n in result.split(b"\0") if n)
    return sorted(n for n in names if (not n.endswith(".md") or n == "docs/opcodes.md")
                  and n not in (str(HERE / INDEX), str(HERE / ARCHIVE), str(RELOCATION)))


def inventory(names):
    result = {}
    for name in names:
        path = Path(name)
        demand(not path.is_absolute() and ".." not in path.parts
               and not path.is_symlink() and path.is_file(), f"missing or unsafe input {name}")
        result[name] = checksum(path)
    return result


def split_route(expected, route, archive):
    """Bind the new storage layout to the original, byte-pinned format 1 manifest."""
    manifest_path, zip_path = str(HERE / "route.json"), str(HERE / "route.zip")
    # Only the format and ZIP digest may change. Check every file hash and all
    # other metadata against the original manifest pinned in evidence.json.
    original = dict(route, format=1, archive=expected[zip_path])
    demand(digest(encode(original)) == expected[manifest_path], "changed original route manifest")
    demand(route["format"] == 2 and route["archive"] == archive, "wrong split route archive")
    expected[manifest_path] = digest(encode(route))
    expected[zip_path] = archive
    for name, path in submission_files(route["top"]).items():
        demand(str(path) not in expected, f"duplicate release input {path}")
        expected[str(path)] = route["files"][name]


def verify_inputs(recorded):
    stamp = digest(encode(recorded))
    expected = recorded
    route = read(HERE / "route.json")
    if "info.yaml" in recorded:
        # The five adapted scripts and four new packaging files have a separate
        # inventory. The route migration must also preserve all original views.
        expected = {str(MOVED.get(k, k)): v for k, v in recorded.items()}
        demand(len(expected) == len(recorded), "ambiguous release path")
        relocation = read(RELOCATION)
        tools = relocation["tools"]
        adapted = {"Makefile", str(HERE / "bundle.py"), str(HERE / "evidence.py"),
                   str(SKY / "verify/release_evidence.py"), str(SKY / "verify/layout.py")}
        added = {"formal/release/evidence.py", str(SKY / ".gitattributes"), str(HERE / "Makefile"),
                 str(SKY / "verify/compare_gds.py")}
        demand(tools.keys() == adapted | added and expected.keys() & tools.keys() == adapted,
               "unexpected release tool changes")
        expected.update(tools)
        split_route(expected, route, relocation["route_archive"])
    if Path(".git").exists():
        diff = set(expected).symmetric_difference(tracked())
        demand(not diff, f"changed source inventory {sorted(diff)}")
    actual = inventory(expected)
    changed = [k for k in expected if expected[k] != actual[k]]
    demand(not changed, f"review and rebuild after changes to {changed}")
    verify_design(route)
    verify_package(route)
    if "info.yaml" in recorded:
        demand(stamp == relocation["input_digest"], "wrong pre-move release inventory")
    return stamp


def targets():
    groups = set(read(CORPUS / "manifest.json")["shards"])
    hosted = set(read(CORPUS / "hosted-manifest.json")["shards"])
    demand(groups == set(read(CORPUS / "arena.json")["groups"]), "different profile partition")
    core = {name_of(t) for t in WAFER}
    wg = {"Corpus.WG"+k+".checked" for k in groups}
    wg.update("Corpus.Calls"+k+".conversations" for k in groups)
    wg.update("Corpus.Host"+k+".hosted" for k in hosted)
    prof = {"Profile.Time"+k+".checked" for k in groups}
    prof.update("Profile.Visit"+k+".verified" for k in groups)
    prof.update(f"Profile.{m}.{t}" for m in ("Verdicts", "Scenario")
                for t in ("inventory", "verified", "routed"))
    prof.update(map(name_of, ("ReleaseProof.wafer", "ArenaPanel.route", "ArenaProof.bounded")))
    example = {"Attest.Candidate."+t for t in
               ("budget", "decision", "turns", "profile", "session", "routed")}
    return {"wafer": core, "candidate": example, "corpus": wg, "profiles": prof,
            "relay": {name_of("RelayExamples.routed")}}


def addition(blobs):
    """Cross-check the user-facing certificate against the exact pilot binary."""
    raw = blobs["tests/add.wasm"]
    proof = blobs["tests/Candidate.v"]
    row = json.loads(blobs["tests/candidate.json"])
    demand(digest(raw) == row["sha256"] ==
           "0695b321cd82d9d981e7ff00b5d8cb930a79de735cc40e53e60a66123f75c611",
           "different pilot binary")
    decl = b"Definition candidate : list N := [" + b";".join(str(b).encode() for b in raw) + b"]."
    demand(digest(proof) == row["theorem_sha256"] and decl in proof.splitlines(),
           "different pilot theorem")
    demand(row["kind"] == "complete" and row["code"] == 1 and row["count"] == 0
           and row["catalog_sha256"] == digest(b"") and row["history"] == []
           and row["boot"] == 704 * row["measurement"]["moves"] + 242 == 1429500402
           and row["guest"] == 286 and row["calls"] == [
               dict(name=b"add".hex(), args=[], line=1, clocks=286, status=0, value=42, callbacks=0)],
           "unexpected pilot outcome")
    return {"binary": row["sha256"], "theorem": row["theorem_sha256"],
            "boot_clocks": row["boot"], "guest_clocks": row["guest"], "value": row["calls"][0]["value"]}


def reports(blobs):
    reports = {k: json.loads(blobs["tests/"+k+".json"]) for k in REPORTS}
    direct = reports["direct"]
    manifest = read(CORPUS / "manifest.json")
    totals = manifest["totals"]
    files = direct["files"]
    mvp = [*range(6), *range(11, 18), 26, 27, *range(32, 37), *range(40, 192)]
    demand(direct["opcodes"] == mvp, "guest opcode coverage changed")
    demand(set(files) == {name+".wast" for name in manifest["files"]} and
           all(f["commands"] > 0 and f["failed"] == 0 for f in files.values()),
           "missing or failing WG script")
    demand(sum(direct["passed"].values()) == totals["commands"] ==
           sum(f["commands"] for f in files.values()), "WG command count changed")
    expected = [totals[f"code_{i}"] for i in range(1, 6)] + [0]
    for k in ("direct", "receipt", "tree"):
        report = reports[k]
        demand(blobs[f"tests/{k}.json"] == blobs[f"tests/{k}-gates.json"],
               f"RTL and gate reports differ for {k}")
        demand(report["failures"] == 0, f"failures in {k}")
        for field in ("files", "passed", "opcodes"):
            demand(report[field] == direct[field], f"different {field} for {k}")
        if k != "direct":
            demand(report["checked_reports"] == expected, f"outcomes changed for {k}")
            demand(report["guest_clocks"] == direct["clocks"], f"guest clocks changed for {k}")
    receipt, tree = reports["receipt"], reports["tree"]
    demand(receipt["clocks"] == direct["clocks"] + receipt["boot_clocks"]
           and receipt["boot_clocks"] > 0, "inconsistent receipt clocks")
    demand(tree["clocks"] == direct["clocks"] and
           tree["boot_store"]["inputs"] == totals["binaries"], "incomplete live catalog run")
    measurements = read(CORPUS / "tree.json")
    indexed = blobs["tests/indexed.jsonl"]
    demand(len(indexed.splitlines()) == totals["binaries"] and
           digest(indexed) == measurements["measurements"] == checksum(CORPUS / "tree.jsonl"),
           "extracted controller differs from the frozen store measurements")
    station = reports["station"]
    demand(not station["failures"], "extracted station failure")
    demand(station["counts"] == dict(commands=totals["commands"],
                                   binaries=totals["binaries"] - totals["with_catalog"],
                                   actions=totals["invoke"] + totals["global_reads"]) and
           station["skipped"] == {k: totals[k] for k in
                                  ("imports", "registration", "shared", "wast_text")},
           "closed station coverage changed")
    return {"addition": addition(blobs), "commands": totals["commands"], "guest_clocks": direct["clocks"],
            "binaries": sum(expected), "verdicts": expected,
            "receipt_boot_clocks": reports["receipt"]["boot_clocks"],
            "tree_service": reports["tree"]["boot_store"]}


def rtl_checks(blobs, release=VERSION):
    """Check the two generated frontend inputs and every SAT time step."""
    for name, count in SAT.items():
        log = blobs[f"sat/{name}.log"]
        core = b"src/sable.v" if release == HISTORICAL else b"src/wafer.v"
        source = core if name in CORE_SAT else b"formal/rtl/numeric_test.v"
        marker = b"Executing Verilog-2005 frontend: "
        inputs = [line.split(marker)[1] for line in log.splitlines() if marker in line]
        demand(inputs == [source, f"test/{name}.v".encode()], f"wrong SAT inputs for {name}")
        steps = log.split(b"Setting up time step ")[1:]
        depth = 5 if name == "fast_numeric" else 2
        demand(len(steps) == depth and all(
            step.startswith(f"{i}:".encode()) and step.count(b"Import proof for assert:") == count
            for i, step in enumerate(steps, 1)), f"missing SAT assertions for {name}")
        demand(b"SAT proof finished - no model found: SUCCESS!" in steps[-1]
               and b"End of script." in steps[-1], f"incomplete SAT proof for {name}")
    rows = blobs["sat/mutations.log"].splitlines()
    detected = [r.split()[1].decode() for r in rows
                if r.startswith(b"PASS ") and b" detected " in r]
    demand(len(rows) == len(SAT) and sorted(detected) == sorted(SAT),
           "missing or duplicate RTL mutation")
    return {"monitors": len(SAT), "assertions": sum(SAT.values()), "mutations": len(detected)}


def summaries(blobs, release):
    markers = {
        "precheck": [b"Precheck passed"],
        "physical": [b"111521 reference ANDs", b"25258 implementation ANDs", SUCCESS],
        "functional": [b"PASS 31233 clock pin trace, all 172", b"PASS exact stack bounds",
                       b"PASS 100 stateful exports"],
        "regression": [b"PASS 792612 differential numeric cases",
                       b"PASS 1316640 Berkeley TestFloat vectors",
                       b"PASS 335129504 Berkeley TestFloat vectors"],
        "fpga": [b"PASS FPGA store result=", b"PASS at 10.00 MHz"],
        "gate-spec": [b"172 opcodes, missing []", b"Matched 24 gate and RTL output bits"],
        "tree-pins": [b"test_guarded_rejection", b"test_revocation", b"\nOK\n"],
        "tree-sessions": [b"test_publication", b"test_trapping_start", b"test_callback",
                          b"test_shared_start", b"\nOK\n"],
        "mutations": [b"interior rejected", b"pin rejected", b"via rejected",
                      b"bridge rejected", SUCCESS],
    }
    for k, phrases in markers.items():
        for phrase in phrases:
            demand(phrase in blobs[f"results/{k}.txt"], f"missing {phrase!r} in {k} log")
    run = json.loads(blobs["results/resources.txt"])
    command = "rocq-sable" if release == HISTORICAL else "rocq-wafer"
    demand(run["status"] == 0 and command in run["command"] and
           min(run["peak_child_bytes"], run["elapsed_seconds"], run["user_seconds"]) > 0,
           "incomplete build measurements")


def verify_logs(path, release=VERSION):
    remaining = targets()
    assumptions = ASSUMPTIONS.copy()
    if release == HISTORICAL:
        # Match the literal declarations and paths in the unmodified archive.
        assumptions["sable"] = assumptions.pop("wafer")
        remaining["sable"] = remaining.pop("wafer")
        for group, names in remaining.items():
            remaining[group] = {n.replace("WAFER", "Sable").replace(".wafer", ".sable")
                                for n in names}
    originals = {k: len(v) for k, v in remaining.items()}
    fixed = {f"assumptions/{k}.log" for k in assumptions}
    fixed.update(f"tests/{k}.json" for k in REPORTS)
    fixed.update(("tests/indexed.jsonl", "tests/add.wasm", "tests/Candidate.v", "tests/candidate.json"))
    fixed.update(f"results/{k}.txt" for k in REQUIRED)
    fixed.update(f"sat/{k}.log" for k in (*SAT, "mutations"))
    seen, blobs = {}, {}
    with tarfile.open(path, "r|xz") as contents:
        for item in contents:
            key = item.name
            p = Path(key)
            demand(item.isfile() and 0 < item.size <= 256*1024**2 and key not in seen,
                   f"invalid log entry {key}")
            demand(len(p.parts) == 2 and p.as_posix() == key, f"unsafe log name {key}")
            stream = contents.extractfile(item)
            if key in fixed:
                demand(item.size <= 8*1024**2, f"oversized report {key}")
                data = stream.read()
                blobs[key] = data
                seen[key] = digest(data)
                continue
            kind = p.stem.split("-")[0]
            demand(p.parent == Path("replay") and p.suffix == ".log" and kind in remaining,
                   f"unrecognized entry {key}")
            h = hashlib.sha256()
            count = len(remaining[kind])
            last = b""
            for line in stream:
                h.update(line)
                if line.startswith(b"  checking cst:"):
                    remaining[kind].discard(line.split(b":", 1)[1].strip().decode())
                if line.strip():
                    last = line.strip()
            demand(last == SUCCESS and len(remaining[kind]) < count, f"incomplete replay {key}")
            seen[key] = h.hexdigest()
    for kind, missing in remaining.items():
        demand(not missing, f"{kind} missing {sorted(missing)}")
    demand(not (fixed - blobs.keys()), f"missing reports {sorted(fixed - blobs.keys())}")
    with tempfile.TemporaryDirectory() as tmp:
        for k, count in assumptions.items():
            file = Path(tmp) / "audit.log"
            file.write_bytes(blobs[f"assumptions/{k}.log"])
            inventory = Path("formal/layout" if k == "metal" else "formal/corpus") / "assumptions.txt"
            subprocess.run([sys.executable, "formal/scripts/assumptions.py", str(inventory),
                            str(file), str(count)], check=True, stdout=subprocess.DEVNULL)
    summaries(blobs, release)
    return {"logs": seen, "required_declarations": originals, "assumption_reports": assumptions,
            "archive": checksum(path), "regressions": reports(blobs), "rtl": rtl_checks(blobs, release)}


def pack(folder, output):
    source = read(folder / "inputs.json")
    verify_inputs(source)
    output.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output) as tmp:
        target = Path(tmp) / ARCHIVE
        with tarfile.open(target, "w:xz", preset=3) as bundle:
            for item in sorted(folder.glob("*/*")):
                demand(not item.is_symlink() and item.is_file(), f"unsafe log {item}")
                header = tarfile.TarInfo(item.relative_to(folder).as_posix())
                header.size = item.stat().st_size
                with item.open("rb") as f:
                    bundle.addfile(header, f)
        manifest = {"release": VERSION, "sources": source, "input_digest": digest(encode(source)),
                    **verify_logs(target)}
        target.replace(output / ARCHIVE)
        (output / INDEX).write_bytes(encode(manifest))


def check(output):
    pinned = read(output / INDEX)
    release = pinned["release"]
    demand(release in (HISTORICAL, VERSION), "unknown version")
    stamp = verify_inputs(pinned["sources"])
    demand(checksum(output / ARCHIVE) == pinned["archive"], "damaged evidence archive")
    expected = {"release": release, "sources": pinned["sources"], "input_digest": stamp,
                **verify_logs(output / ARCHIVE, release)}
    if release == HISTORICAL:
        expected["recorded_input_digest"] = RECORDED_INPUT
        print(f"{release} logs are historical. They predate the WAFER rename.")
    demand(expected == pinned, "evidence index disagrees with the logs")
    if "info.yaml" in pinned["sources"]:
        print("Checked the split SKY 27a package against the original route manifest")
    print(f"Recorded WAFER source SHA-256 {stamp}")
    print(len(pinned["sources"]), "inputs,", len(pinned["logs"]), "logs,",
          sum(ASSUMPTIONS.values()), "assumption reports")
    print("Required declarations", pinned["required_declarations"])
    print("Generated RTL", pinned["rtl"])
    print("Matched all three WG RTL and gate reports")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=HERE)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--lock", type=Path, help="write a source inventory before the clean build")
    mode.add_argument("--pack", type=Path, help="record a completed release log directory")
    args = parser.parse_args()
    if args.lock:
        inputs = inventory(tracked())
        print(verify_inputs(inputs))
        args.lock.parent.mkdir(parents=True, exist_ok=True)
        with args.lock.open("xb") as f:
            f.write(encode(inputs))
        return
    if args.pack:
        pack(args.pack, args.output)
    check(args.output)


if __name__ == "__main__":
    main()
