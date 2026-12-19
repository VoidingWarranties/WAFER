#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Propose one closed boot and invocation certificate for Rocq to check."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import tempfile

import boot
from collect import Capture
from generate import unsigned, write
from sable import Trap


def propose(code, calls):
    if len(code) > boot.PORTS["candidate"]:
        raise ValueError("candidate exceeds the input buffer")
    request = {"line": 0, "type": "module"}
    sim = Capture({id(request)})
    sim.command = request
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / "candidate.wasm"
        file.write_bytes(code)
        try:
            module = sim.instantiate(file)
        except (boot.Malformed, boot.Invalid, boot.Unlinked, boot.SegmentBounds,
                boot.StartTrap, boot.Capacity):
            if calls:
                raise ValueError("cannot certify calls after failed boot or start") from None
        else:
            for i, (name, *args) in enumerate(calls, 1):
                request["line"] = i
                if not isinstance(name, str):
                    raise ValueError("the export key must be a string")
                for bits in args:
                    unsigned(bits)
                try:
                    sim.invoke(module, name, args)
                except Trap as e:
                    if not 1 <= e.code <= 7 and e.code != 9:
                        raise
    (row,) = sim.entries.values()
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--file", type=Path, default=os.getenv("CERT_INPUT"))
    parser.add_argument("--calls", default=os.getenv("CERT_CALLS") or "[]",
                        help='JSON list of export names and unsigned argument bits, e.g. [["add",40,2]]')
    args = parser.parse_args()
    if not args.file or not args.file.is_file() or not __debug__:
        parser.error("specify a candidate file and enable Python assertions")
    calls = json.loads(args.calls)
    if not isinstance(calls, list) or any(not isinstance(c, list) or not c for c in calls):
        parser.error("expected a JSON array of nonempty arrays")
    code = args.file.read_bytes()
    row = propose(code, calls)
    target = Path("build/certificate/LocalProof.v")
    write([("candidate.wasm", row)], target, combined=True)
    report = {"sha256": hashlib.sha256(code).hexdigest(), "calls": row["calls"],
              "boot": row["clocks"], "decision": row["code"]}
    target.with_suffix(".json").write_text(json.dumps(report, indent=2) + "\n")
    print("Proposed replay", json.dumps(report, separators=(",", ":")))


if __name__ == "__main__":
    main()
