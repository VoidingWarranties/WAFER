#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Bind proposed clock counts to fresh copies of the official binary tests.

This is an index and a coverage check, outside the proof. The Rocq terms
carry the actual bytes, import vectors, arguments and results. Reconstruct
them from WAST instead of storing another copy of the upstream corpus.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

import generate
from sable import Reader
from spec import compile_wast
from station_spec import check, requests


HERE = Path("formal/corpus")
BUILD = Path("build/corpus")
PROOFS = BUILD / "proofs"


def encode(x):
    return (json.dumps(x, separators=(",", ":")) + "\n").encode()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def has_start(code):
    r = Reader(code)
    r.take(8)
    while r.pos < len(r.data):
        if r.byte() == 8:
            return True
        r.vector()
    return False


def compact(rows):
    catalogs = []
    hints = []
    for r in rows.values():
        binding = [r["count"], r["catalog"]]
        if binding not in catalogs:
            catalogs.append(binding)
        hints.append([r["code"], r["clocks"], catalogs.index(binding),
                      [[c["status"], c["value"], c["clocks"]] for c in r["calls"]]])
    return [catalogs, hints]


def expand(path, packed, stats):
    catalogs, hints = packed
    rows = {}
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        commands = compile_wast(path, folder)
        stats["commands"] += len(commands)
        skip = Counter()
        standalone = {file.name: actions for file, _, actions in requests(commands, folder, skip)}
        stats.update(skip)
        binaries = [c for c in commands if "filename" in c and c.get("module_type") != "text"]
        for c, (decision, ticks, index, answers) in zip(binaries, hints, strict=True):
            name, line, kind = c["filename"], c["line"], c["type"]
            assert name not in rows and decision in {
                "assert_invalid": [3], "assert_malformed": [2], "assert_unlinkable": [4, 5],
                "module": [1], "assert_uninstantiable": [1]}[kind]
            count, catalog = catalogs[index]
            assert (name in standalone) == (count == 0) == (catalog == "")
            code = (folder / name).read_bytes()
            calls = []
            if name in standalone:
                if decision == 1 and has_start(code):
                    calls.append(dict(name=None, args=[], line=line, status=int(kind != "module"), value=None))
                    stats["start"] += 1
                for action in standalone[name]:
                    a = action["action"]
                    if a["type"] == "get":
                        stats["global_reads"] += 1
                        continue
                    status, value, _ = answers[len(calls)]
                    check(action, dict(event="return", status=status,
                                       bits=None if value is None else hex(value)))
                    calls.append(dict(name=a["field"].encode().hex(),
                                      args=[int(x["value"]) for x in a["args"]],
                                      line=action["line"], status=status, value=value))
                    stats["invoke"] += 1
            for call, (status, value, clocks) in zip(calls, answers, strict=True):
                assert (status, value) == (call["status"], call["value"])
                call["clocks"] = clocks
                stats["status_" + str(status)] += 1
                stats["guest_clocks"] += clocks
            rows[name] = dict(line=line, kind=kind, module=code.hex(), count=count, catalog=catalog,
                              calls=calls, code=decision, clocks=ticks)
            stats["boot_clocks"] += ticks
            stats["code_" + str(decision)] += 1
            stats["binaries"] += 1
            stats["bytes"] += len(code)
            stats["with_catalog"] += int(count != 0)
            stats["closed_grants"] += int(decision == 1 and not count)
    return rows


def totals(rows):
    calls = [c for r in rows.values() for c in r["calls"]]
    return dict(boot=sum(r["clocks"] for r in rows.values()), guest=sum(c["clocks"] for c in calls),
                modules=len(rows), calls=len(calls))


def groups(summary):
    jobs = dict(table=["br_table"], stack=["skip-stack-guard-page"], names=["names"],
                growth=["memory_grow"], indirect=["call_indirect"])
    rest = sorted(set(summary) - {x[0] for x in jobs.values()})
    weight, index, calls = 0, 0, 0
    for file in rest:
        row = summary[file]
        size = row["boot"] + row["guest"]
        if weight and (weight+size > 180_000_000 or calls+row["calls"] > 3400):
            index += 1
            weight, calls = 0, 0
        jobs.setdefault(f"set{index:02}", []).append(file)
        weight += size
        calls += row["calls"]
    return jobs


def split(files, data):
    # Isolate slow cases and oversized negative indices without dropping
    # duplicate binary vectors or silently discarding an invocation.
    grouped = {}
    for key, names in groups(files).items():
        for x in names:
            for filename, row in data[x].items():
                group = key
                if generate.large_negative(row):
                    group = "wide"
                elif key == "table" and filename != "br_table.0.wasm":
                    group = "table_negative"
                grouped.setdefault(group, []).append((filename, row))
    assert sorted(f for group in grouped.values() for f, _ in group) == sorted(
        f for batch in data.values() for f in batch)
    return grouped


def proof_files(name, rows):
    boot = "WG" + name
    path = PROOFS / (boot + ".v")
    action = PROOFS / ("Calls" + name + ".v")
    generate.write(rows, path)
    generate.write(rows, action, proof=boot)
    binding = {p.name: sha(p.read_bytes()) for p in sorted(PROOFS.glob(boot+".blob_*.bin"))}
    return dict(loader=sha(path.read_bytes()), calls=sha(action.read_bytes()),
                arrays=sha(encode(binding)))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("core", type=Path)
    p.add_argument("--record", action="store_true", help="refresh reviewed hints from a full run")
    args = p.parse_args()
    if not __debug__:
        p.error("Python assertions must be enabled")
    version = subprocess.check_output(["wast2json", "--version"], text=True).strip()
    assert version == "1.0.36", version
    sources = sorted(args.core.glob("*.wast"))
    assert len(sources) == 73
    hints = HERE / "hints.jsonl"
    summary = HERE / "manifest.json"
    packed = {} if args.record else dict(map(json.loads, hints.read_text().splitlines()))
    files, data, stats = {}, {}, Counter()
    for src in sources:
        key = src.stem
        if args.record:
            captured = (BUILD / "input" / (key + ".json")).read_bytes()
            packed[key] = compact(json.loads(captured))
        batch = data[key] = expand(src, packed[key], stats)
        if args.record:
            assert encode(batch) == captured, key
        files[key] = dict(source=sha(src.read_bytes()), sample=sha(encode(batch)), **totals(batch))
    raw = b"".join(encode([name, packed[name]]) for name in files)
    assert stats["commands"] == 19270 and stats["binaries"] == 2527
    assert [stats["code_"+str(i)] for i in range(1, 6)] == [782, 661, 989, 63, 32]
    proof = {}
    for key, samples in split(files, data).items():
        proof[key] = dict(cases=totals(dict(samples)), order=sha(encode([k for k, _ in samples])),
                          **proof_files(key, samples))
    info = dict(wabt=version, hints=sha(raw), totals=dict(sorted(stats.items())),
                shards=proof, files=files)
    manifest = json.dumps(info, indent=2) + "\n"
    if args.record:
        hints.write_bytes(raw)
        summary.write_text(manifest)
    else:
        assert hints.read_bytes() == raw, "hints changed"
        assert summary.read_text() == manifest, "coverage, test source or certificates changed"
    print(json.dumps(info["totals"]))
    print("Reconstructed", len(proof), "proof groups")


if __name__ == "__main__":
    main()
