#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Index the exact proof statements against the commands of the WG 1.0 suite.

This is an input audit. The proof compiler and kernel replay are separate.
Positions in each file are one-based command ordinals in the WABT output.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import tempfile

import host_suite
import relay
import spec
from station_spec import requests
import suite


def ranges(points):
    result = []
    while points:
        first = last = min(points)
        points.remove(first)
        while last+1 in points:
            last += 1
            points.remove(last)
        result.append(str(first) if first == last else f"{first}-{last}")
    return ",".join(result)


def assign(file, rows, counts):
    positions = {}
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        commands = spec.compile_wast(file, directory)
        independent = requests(commands, directory, Counter())
        closed = {id(cmd) for _, _, actions in independent for cmd in actions
                  if cmd["action"]["type"] == "invoke"}
        batches = host_suite.assign(file, rows, Counter(), commands, directory)
        hosted = {id(cmd) for actions in batches.values() for cmd in actions}
        assert not closed.intersection(hosted)
        for idx, cmd in enumerate(commands, 1):
            linked = relay.included(file.stem, cmd)
            if cmd.get("module_type") == "text":
                assert cmd["type"] == "assert_malformed" and not linked
                label = "text"
            elif "filename" in cmd:
                row = rows[cmd["filename"]]
                assert row["module"] == (directory / cmd["filename"]).read_bytes().hex()
                assert row["kind"] == cmd["type"] and row["line"] == cmd["line"]
                label = "load"
            elif id(cmd) in closed:
                label = "closed"
            elif id(cmd) in hosted:
                label = "hosted"
            else:
                assert linked, (file.name, idx, cmd)
                if cmd["type"] == "register":
                    label = "bind"
                else:
                    label = {"invoke": "invoke", "get": "read"}[cmd["action"]["type"]]
            counts[label] += 1
            positions.setdefault(label, set()).add(idx)
            if linked:
                counts["relay"] += 1
                positions.setdefault("relay", set()).add(idx)
        assert len(positions.get("load", ())) == len(rows)
        assert len(positions.get("closed", ())) == len(closed)
        assert len(positions.get("hosted", ())) == len(hosted)
    return {name: ranges(indices) for name, indices in sorted(positions.items())}


def audit(core):
    version = subprocess.check_output(["wast2json", "--version"], text=True).strip()
    assert version == "1.0.36"
    manifest, data, proposals = host_suite.load(core, False)
    assert set(data) == {path.stem for path in core.glob("*.wast")} and len(data) == 73
    host_suite.write(manifest, data, proposals, False)
    shared = relay.verify(core)
    shards = {}
    groups = suite.split(manifest["files"], data)
    assert set(groups) == set(manifest["shards"])
    owners = {name: key for key in data for name in data[key]}
    for group, samples in groups.items():
        info = manifest["shards"][group]
        assert suite.sha(suite.encode([k for k, _ in samples])) == info["order"]
        for label, digest in suite.proof_files(group, samples).items():
            assert info[label] == digest, (group, label)
        for key in {owners[name] for name, _ in samples}:
            shards.setdefault(key, []).append(group)
    counts = Counter()
    files = {}
    for key, rows in data.items():
        labels = assign(core/(key+".wast"), rows, counts)
        files[key] = dict(shards=sorted(shards.get(key, [])), **labels)
    assert counts["relay"] == sum(shared["counts"].values())
    assert sum(counts.values())-counts["relay"] == manifest["totals"]["commands"] == 19270
    assert counts["load"] == 2527 and counts["text"] == 430
    assert counts["bind"] == 10 and counts["read"] == 11
    assert counts["closed"] == 16178 and counts["hosted"] == 35
    return dict(wabt=version, counts=dict(counts), sources={
        name: suite.sha((suite.HERE / name).read_bytes()) for name in
        ["manifest.json", "hosted-manifest.json", "relay.json"]}, files=files)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("enable Python assertions")
    report = audit(args.core)
    target = suite.HERE / "coverage.json"
    text = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.record:
        target.write_text(text)
    assert target.read_text() == text, "coverage index changed"
    print("WG command index", report["counts"])


if __name__ == "__main__":
    main()
