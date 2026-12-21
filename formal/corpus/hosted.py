#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Propose a hosted proof from one execution of the gated runner."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

from generate import emit, loader, observed, unsigned, vector


OUT = Path("build/certificate")
TAGS = {"i32": 127, "i64": 126, "f32": 125, "f64": 124}
FAILURE = {"malformed": "BadBytes", "invalid": "Invalid", "unlinked": "Unlinked",
           "segment": "Segment", "workspace": "Exhausted"}


def drive(code, count, catalog, requests):
    with tempfile.TemporaryDirectory() as folder:
        guest, env = Path(folder) / "guest", Path(folder) / "catalog"
        guest.write_bytes(code)
        env.write_bytes(catalog)
        cmd = ["prlimit", "--stack=268435456", "--", "build/rocq/wafer-run",
               "--trace", "--catalog", unsigned(count, 32), str(env), str(guest)]
        for name, *args in requests:
            if not isinstance(name, str):
                raise ValueError("expected a UTF-8 export name")
            cmd.extend(["--hex-name", name.encode().hex(), *map(unsigned, args)])
        p = subprocess.run(cmd, text=True, capture_output=True)
        if p.returncode not in (0, 3):
            raise ValueError(p.stderr or p.stdout[-500:] or f"runner exited with {p.returncode}")
    return [json.loads(line) for line in p.stdout.splitlines()]


def propose(code, count, catalog, requests):
    events = drive(code, count, catalog, requests)
    calls, history = [], []
    last = events[-1]
    kind = last["event"]
    if last["stalls"]:
        raise ValueError("need an unstalled trace")
    row = {"kind": kind, "module": code.hex(), "catalog": catalog.hex(), "count": count,
           "clocks": last["boot"], "code": 1, "line": 0, "calls": calls, "history": history}
    if kind in FAILURE:
        if requests:
            raise ValueError("cannot request exports after failed boot")
        row["code"] = 1 + last["reason"]
        return row
    if kind not in ("complete", "start-trap") or kind == "start-trap" and requests:
        raise ValueError(f"cannot attest the requested session ({kind})")
    history.extend([[TAGS[t], int(x, 16)] for t, x in e["args"]]
                   for e in events if e["event"] == "callback")
    phases = [e for e in events if e["event"] == "phase"]
    if phases.pop(0) != {"event": "phase", "phase": "boot", "active": last["boot"], "callbacks": 0}:
        raise ValueError("missing boot boundary")
    if last["start"]:
        n = len(history) if kind == "start-trap" else phases.pop(0)["callbacks"]
        calls.append({"name": None, "args": [], "clocks": last["start"], "status": last["status"],
                      "line": 0, "value": None, "callbacks": n})
    replies = [e for e in events if e["event"] == "return"]
    for i, (phase, reply, (name, *args)) in enumerate(zip(phases, replies, requests, strict=True), 1):
        if phase["phase"] != "call" or reply["status"] > 7:
            raise ValueError(f"unsupported call outcome {reply}")
        calls.append({"name": name.encode().hex(), "args": args, "line": i,
                      "clocks": phase["active"], "status": reply["status"],
                      "value": None if reply["bits"] is None else int(reply["bits"], 16),
                      "callbacks": phase["callbacks"]})
    if (sum(c["clocks"] for c in calls) != last["start"]+last["guest"] or
            (calls[-1]["callbacks"] if calls else 0) != len(history)):
        raise ValueError("inconsistent phase boundaries")
    return row


def render(row, target):
    prelude = loader([("candidate.wasm", row)], target)
    lines = [prelude, "From WAFER Require Import TagCases.",
             "Theorem boot_proof : RapidBoot.verified example_0.",
             "Proof. exact (List.Forall_inv checked). Qed."]
    if row["kind"] in FAILURE:
        reason = FAILURE[row["kind"]]
        lines.extend([f"Theorem denied : TagCases.refusal example_0 Install.{reason}.",
                      "Proof. apply TagCases.deny; [exact boot_proof|reflexivity]. Qed."])
    else:
        def event(args):
            return vector(args, lambda a: f"({unsigned(a[0],8)},{unsigned(a[1])})")

        def record(call):
            return observed(call) + f" (List.firstn {unsigned(call['callbacks'])}%nat history)"

        published = "false" if row["kind"] == "start-trap" else "true"
        lines.extend([
            "Import EchoCheck.",
            "Definition history : list event := " + vector(row["history"], event) + ".",
            "Definition turns : list observation := " + vector(row["calls"], record) + ".",
            "Theorem session : TagSystem.example example_0 turns.",
            "Proof. apply TagSystem.certify; [exact boot_proof|vm_compute;reflexivity|vm_compute;reflexivity]. Qed.",
            "Theorem publication g a ds last : TagSystem.actual example_0 g turns a ds last ->",
            f"  Bench.published last {published}.",
            "Proof. intro A. destruct boot_proof as [X [N [Y _]]].",
            "  exact (TagCases.publication _ _ _ _ _ _ (conj X (conj N Y)) A). Qed."
        ])
    return "\n".join(lines)+"\n"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--file", type=Path, default=os.getenv("CERT_INPUT"))
    p.add_argument("--catalog", type=Path, default=os.getenv("CERT_CATALOG"))
    p.add_argument("--count", type=int, default=os.getenv("CERT_COUNT"))
    p.add_argument("--calls", default=os.getenv("CERT_CALLS") or "[]")
    args = p.parse_args()
    if not args.file or not args.catalog or args.count is None:
        p.error("provide a binary, catalog file and object count")
    requests = json.loads(args.calls)
    if not isinstance(requests, list) or any(not isinstance(c, list) or not c for c in requests):
        p.error("expected a JSON array of nonempty arrays")
    code, catalog = args.file.read_bytes(), args.catalog.read_bytes()
    row = propose(code, args.count, catalog, requests)
    OUT.mkdir(parents=True, exist_ok=True)
    target = OUT / "LocalProof.v"
    emit(target, render(row, target).encode())
    report = {k: v for k, v in row.items() if k not in ("module", "catalog", "line")}
    report["sha256"] = hashlib.sha256(code).hexdigest()
    report["catalog_sha256"] = hashlib.sha256(catalog).hexdigest()
    target.with_suffix(".json").write_text(json.dumps(report, indent=2)+"\n")
    print("Proposed", row["kind"], "with", len(row["calls"]), "turns and", len(row["history"]), "callbacks")


if __name__ == "__main__":
    main()
