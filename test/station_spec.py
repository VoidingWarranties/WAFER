# SPDX-License-Identifier: Apache-2.0
"""Replay the independent binaries and their assertions with sable-run.

The external interface here has no host dictionary. Report every case that
requires host bindings or cross-instance aliasing separately. WABT parses
the input test format. Only the extracted service supplies memory and
decides acceptance of the binary, even for negative cases.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import tempfile

from sable import Reader, TRAPS
from spec import compile_wast, verify_value


def imports(path):
    # Called only for well-formed modules. Classify dependencies before
    # observing any verdict from the service.
    r = Reader(path.read_bytes())
    r.take(8)
    while r.pos < len(r.data):
        section = r.byte()
        payload = r.vector()
        if section == 2:
            rows = Reader(payload)
            for _ in range(rows.leb()):
                yield rows.name()
                rows.name()
                kind = rows.byte()
                if kind == 0:
                    rows.leb()
                elif kind in (1, 2):
                    if kind == 1:
                        rows.byte()
                    rows.limits()
                else:
                    assert kind == 3
                    rows.take(2)
            assert rows.pos == len(payload)
            return


def requests(commands, directory, skip):
    active = {}
    registered = {}
    batches = []
    for cmd in commands:
        kind = cmd["type"]
        if "filename" in cmd:
            path = directory / cmd["filename"]
            if cmd.get("module_type") == "text":
                skip["wast_text"] += 1
            elif kind in ("assert_invalid", "assert_malformed"):
                batches.append((path, cmd, []))
            else:
                dependencies = set(imports(path))
                # After a second instance has seen an exported object,
                # the original owner can observe changes. Keep its
                # independent prefix and count the rest as shared.
                for name in dependencies.intersection(registered):
                    registered[name]["shared"] = True
                reason = "imports" if dependencies else None
                actions = []
                if reason:
                    skip[reason] += 1
                else:
                    batches.append((path, cmd, actions))
                if kind == "module":
                    active[None] = active[cmd.get("name")] = dict(
                        reason=reason, actions=actions, shared=False)
        elif kind == "register":
            registered[cmd["as"]] = active[cmd.get("name")]
            skip["registration"] += 1
        else:
            instance = active[cmd["action"].get("module")]
            reason = instance["reason"] or ("shared" if instance["shared"] else None)
            if reason:
                skip[reason] += 1
            else:
                instance["actions"].append(cmd)
    return batches


def check(command, event):
    action = command["action"]
    if action["type"] == "get":
        assert event["event"] == "get"
        verify_value(int(event["bits"], 16), command["expected"])
        return
    assert event["event"] == "return"
    code = event["status"]
    kind = command["type"]
    if kind == "assert_exhaustion":
        assert code == 9
    elif kind == "assert_trap":
        assert code in range(1, 8)
        assert re.sub(r" [0-9]+$", "", command["text"]) in TRAPS[code]
    else:
        assert code == 0
        if kind == "assert_return":
            verify_value(None if event["bits"] is None else int(event["bits"], 16),
                         command["expected"])
        else:
            assert kind == "action"


def run(path, module, calls, seed, clocks):
    cmd = ["prlimit", "--as=1073741824", "--stack=268435456", "--",
           "build/rocq/sable-run", "--seed", str(seed), "--limit", "3000000000", path]
    for c in calls:
        action = c["action"]
        key = action["field"].encode().hex()
        if action["type"] == "get":
            cmd.extend(["--get-hex", key])
        else:
            assert action["type"] == "invoke"
            cmd.extend(["--hex-name", key, *(v["value"] for v in action["args"])])
    run = subprocess.run(cmd, capture_output=True, text=True, timeout=5400)
    events = [json.loads(line) for line in run.stdout.splitlines()]
    expect = {"assert_malformed": "malformed", "assert_invalid": "invalid",
              "assert_unlinkable": "segment", "assert_uninstantiable": "start-trap",
              "module": "complete"}[module["type"]]
    assert run.returncode == (0 if expect == "complete" else 3), (run.returncode, run.stderr, events[-1:])
    outcome = events.pop()
    assert outcome["event"] == expect, (outcome, expect)
    if expect == "complete":
        assert events.pop(0) == {"event": "publish"}
    elif expect == "start-trap":
        assert outcome["status"] == 1
    assert len(calls) == len(events), (len(calls), len(events))
    for c, result in zip(calls, events):
        try:
            check(c, result)
        except (AssertionError, TypeError) as ex:
            raise AssertionError((c, result)) from ex
    clocks.update({k: outcome[k] for k in ("boot", "start", "guest", "stalls", "records", "clocks")})


def suite(files, seed):
    skipped, totals, clocks = Counter(), Counter(), Counter()
    failures = []
    for file in files:
        with tempfile.TemporaryDirectory() as d:
            commands = compile_wast(file, Path(d))
            batches = requests(commands, Path(d), skipped)
            for path, mod, calls in batches:
                try:
                    run(path, mod, calls, seed, clocks)
                except (AssertionError, subprocess.TimeoutExpired) as ex:
                    failures.append(path.name)
                    print(f"{file.name}:{mod['line']} {path.name} {str(ex)[:500]}", flush=True)
                totals["binaries"] += 1
                totals["actions"] += len(calls)
            totals["commands"] += len(commands)
            print(f"{file.name} {len(batches)} binaries, {sum(len(s) for _,_,s in batches)} actions,"
                  f" {len(failures)} cumulative failures", flush=True)
    assert totals["commands"] == totals["binaries"] + totals["actions"] + sum(skipped.values())
    report = dict(files=len(files), seed=seed, counts=totals, skipped=skipped,
                  activity=clocks, failures=failures)
    print(json.dumps(report, sort_keys=True))
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("files", type=Path, nargs="+")
    parser.add_argument("--seed", type=int, default=20903)
    args = parser.parse_args()
    full = len(args.files) == 1 and args.files[0].is_dir()
    selected = sorted(args.files[0].glob("*.wast")) if full else args.files
    if not selected or not __debug__:
        parser.error("require core WAST files with Python assertions enabled")
    report = suite(selected, args.seed)
    if full:
        Path("build/station-spec-report.json").write_text(json.dumps(report, indent=2, sort_keys=True)+"\n")
    raise SystemExit(bool(report["failures"]))
