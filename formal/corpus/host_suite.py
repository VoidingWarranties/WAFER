#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Replay the catalog-bearing WG 1.0 cases through the extracted service.

Use the same frozen catalogs as the primary certificates. Preserve the
independent invocation sequences and start effects. A catalog alone cannot
recreate a different live Wasm instance, an imported nonempty heap or
an arbitrary function implementation. Identify those actions separately.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import tempfile

import generate
import hosted
import suite
from spec import compile_wast
from station_spec import check, imports


def batches(file, data, counts):
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        commands = compile_wast(file, directory)
        return assign(file, data, counts, commands, directory)


def assign(file, data, counts, commands, directory):
    active, jobs = {}, {}
    for c in commands:
        kind = c["type"]
        if "filename" in c and c.get("module_type") != "text":
            name = c["filename"]
            r = data[name]
            if r["count"]:
                # In imports.wast the only action that calls a
                # registered function uses test.func-i64->i64. Its
                # behavior is precisely the first i64 argument.
                deps = set(imports(directory / name))
                independent = deps <= {"spectest"} or (
                    file.stem == "imports" and deps == {"spectest", "test"})
                jobs[name] = []
                active_job = (name, independent)
            else:
                active_job = None
            if kind == "module":
                active[None] = active[c.get("name")] = active_job
        elif "action" in c:
            action = c["action"]
            job = active[action.get("module")]
            if job is None:
                continue
            name, independent = job
            if not independent or action["type"] != "invoke":
                counts["registered_actions"] += 1
                continue
            jobs[name].append(c)
    return jobs


def inputs(commands):
    return [[a["field"], *(int(v["value"]) for v in a["args"])]
            for a in (cmd["action"] for cmd in commands)]


def capture(row, commands):
    proposal = hosted.propose(bytes.fromhex(row["module"]), row["count"],
                              bytes.fromhex(row["catalog"]), inputs(commands))
    assert proposal["clocks"] == row["clocks"] and proposal["code"] == row["code"]
    return {key: proposal[key] for key in ("kind", "calls", "history")}


def verify(row, commands, transcript, counts):
    code = row["code"]
    kind = transcript["kind"]
    calls = transcript["calls"]
    log = transcript["history"]
    start = code == 1 and suite.has_start(bytes.fromhex(row["module"]))
    assert kind == {1: "start-trap" if row["kind"] == "assert_uninstantiable" else "complete",
                    4: "unlinked", 5: "segment"}[code]
    if start:
        first = calls[0]
        assert (first["name"], first["args"], first["value"]) == (None, [], None)
        assert first["status"] == int(kind == "start-trap")
        counts["starts"] += 1
    for index, (cmd, call) in enumerate(zip(commands, calls[int(start):], strict=True), 1):
        assert [bytes.fromhex(call["name"]).decode(), *call["args"]] == inputs([cmd])[0]
        assert call["line"] == index
        value = call["value"]
        check(cmd, dict(event="return", status=call["status"],
                        bits=None if value is None else hex(value)))
        counts["invocations"] += 1
    n = 0
    for call in calls:
        assert n <= call["callbacks"] <= len(log)
        n = call["callbacks"]
        counts["guest_clocks"] += call["clocks"]
    assert n == len(log)
    counts[kind] += 1
    counts["callbacks"] += len(log)
    counts["boot_clocks"] += row["clocks"]
    counts["modules"] += 1


def load(core, record):
    manifest = json.loads((suite.HERE / "manifest.json").read_text())
    packed = dict(map(json.loads, (suite.HERE / "hints.jsonl").read_text().splitlines()))
    counts, data = Counter(), {}
    output = suite.HERE / "hosted.json"
    proposed = {} if record else json.loads(output.read_text())["proposals"]
    seen = set()
    for key, info in manifest["files"].items():
        file = core / (key+".wast")
        assert suite.sha(file.read_bytes()) == info["source"]
        rows = data[key] = suite.expand(file, packed[key], Counter())
        assert suite.sha(suite.encode(rows)) == info["sample"]
        if not any(r["count"] for r in rows.values()):
            continue
        for name, commands in batches(file, rows, counts).items():
            row = rows[name]
            if record:
                print("Running", name, len(commands), flush=True)
                proposed[name] = capture(row, commands)
            verify(row, commands, proposed[name], counts)
            seen.add(name)
    assert set(proposed) == seen and len(seen) == manifest["totals"]["with_catalog"]
    summary = json.dumps(dict(counts=counts, proposals=proposed), sort_keys=True, separators=(",", ":"))+"\n"
    if record:
        output.write_text(summary)
    else:
        assert output.read_text() == summary
    print(json.dumps(counts, sort_keys=True))
    return manifest, data, proposed


def observation(row):
    if row["kind"] in hosted.FAILURE:
        return "Rejection Install." + hosted.FAILURE[row["kind"]]

    def event(values):
        return generate.vector(values, lambda a:
                               f"({generate.unsigned(a[0], 8)},{generate.unsigned(a[1])})")

    def render(call):
        args = row["history"][:call["callbacks"]]
        return generate.observed(call) + " " + generate.vector(args, event)

    released = "false" if row["kind"] == "start-trap" else "true"
    return f"Session {released} " + generate.vector(row["calls"], render)


def generate_group(group, samples, proposals):
    wg = "WG" + generate.label(group)
    lines = ["From Sable Require Import TagBatch.",
             "From Coq Require Import List NArith.",
             f"From Corpus Require {wg}.",
             "Import ListNotations EchoCheck TagBatch.",
             "Local Open Scope N_scope."]
    index = []
    for i, (name, _) in enumerate(samples):
        if name in proposals:
            lines.extend([f"(* {generate.label(name)} *)",
                          f"Definition case_{i} := {observation(proposals[name])}."])
            index.append(f"case_{i}")
        else:
            index.append("Independent")
    lines.extend(["Definition outcomes : list outcome := " + generate.vector(index) + ".",
                  f"Theorem hosted : Forall2 TagBatch.verified {wg}.inputs outcomes.",
                  f"Proof. apply TagBatch.certify. exact {wg}.checked. Time vm_compute. reflexivity. Time Qed."])
    source = ("\n".join(lines)+"\n").encode()
    generate.emit(suite.PROOFS / f"Host{group}.v", source)
    return suite.sha(source)


def write(manifest, data, proposals, record):
    suite.PROOFS.mkdir(parents=True, exist_ok=True)
    index = {}
    for name, samples in suite.split(manifest["files"], data).items():
        assert suite.sha(suite.encode([k for k, _ in samples])) == manifest["shards"][name]["order"]
        if any(key in proposals for key, _ in samples):
            index[name] = generate_group(name, samples, proposals)
    path = suite.HERE / "hosted-manifest.json"
    report = {"proposals": suite.sha((suite.HERE / "hosted.json").read_bytes()),
              "corpus": suite.sha((suite.HERE / "manifest.json").read_bytes()), "shards": index}
    body = json.dumps(report, indent=2)+"\n"
    if record:
        path.write_text(body)
    else:
        assert path.read_text() == body, "hosted evidence changed"
    print("Reconstructed hosted proofs for", *index)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Python assertions must be enabled")
    write(*load(args.core, args.record), args.record)


if __name__ == "__main__":
    main()
