#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Propose a per-binary resource, outcome, call and physical trace proof."""
import argparse
from dataclasses import asdict
from hashlib import sha256
import json
import os
from pathlib import Path
import struct

import generate
import hosted
import treeboot
import visits


OUT = Path("build/tree-certificate")
REASONS = ("complete", "malformed", "invalid", "unlinked", "segment", "workspace")


def propose(code, count, catalog, requests):
    generate.unsigned(count, 32)
    output, stats = treeboot.profile(code, count, catalog)
    if not output or output[0] >= len(REASONS):
        raise ValueError("unusable boot result, check catalog encoding")
    if output[0]:
        if len(output) != 1 or requests:
            raise ValueError("boot rejected the candidate, cannot call its exports")
        row = dict(kind=REASONS[output[0]], count=count, module=code.hex(), catalog=catalog.hex(),
                   code=1+output[0], history=[], calls=[])
    else:
        # Obtain suggested guest observations from the independent, faster
        # implementation. Rocq recomputes the entire evaluator path below.
        row = hosted.propose(code, count, catalog, requests)
        if row["code"] != 1:
            raise ValueError("disagreement between the two boot paths")
        del row["line"], row["clocks"]
    width = min(4194303, 1 << max(16, stats.nodes.bit_length()))
    if stats.nodes > width:
        raise ValueError("proposal exceeds dense proof checker's array bound")
    row.update(measurement=asdict(stats), width=width, boot=242+704*stats.moves,
               guest=sum(t["clocks"] for t in row["calls"]))
    return row


def render(row, out):
    lazy = generate.large_negative(row)
    # Scope the notation imports so Print Assumptions uses the same
    # qualified identifiers as the separate release and corpus audits.
    text = ["From WAFER Require Import ArenaPanel.",
            "From Coq Require List NArith ZArith Uint63.",
            'Declare ML Module "wafer_data.words".',
            "Section Certificate.",
            "Import List NArith ZArith Uint63 ListNotations EchoCheck.",
            "Local Open Scope N_scope."]
    for key in ("module", "catalog"):
        name = "candidate" if key == "module" else "environment"
        raw = bytes.fromhex(row[key])
        if len(raw) <= 128 or lazy:
            text.append(f"Definition {name} : list N := {generate.data(row[key])}.")
        else:
            path = out / (name + ".words")
            generate.emit(path, struct.pack(f"<{len(raw)}Q", *raw))
            text += [f'WAFERWords raw_{name} "{path}".',
                     f"Definition {name} := ArenaStamp.blob raw_{name}."]
    number = generate.unsigned
    code, count = number(row["code"], 8), number(row["count"], 32)
    moves, width = number(row["measurement"]["moves"]), number(row["width"], 32)
    text += [
        f"Definition trial := ArenaStamp.Input candidate {count} environment {code} {moves} {width}%uint63.",
        f"Definition replies : list observation := {visits.turns(row)}.",
        "Theorem budget : ArenaStamp.timed trial.",
        "Proof. vm_compute. reflexivity. Qed.",
        "Theorem decision : ArenaTrial.valid trial.",
        "Proof. apply ArenaTrial.classified. " + ("lazy." if lazy else "vm_compute.") + " reflexivity. Qed.",
        "Theorem turns : ArenaGuest.record trial replies.",
        "Proof. apply ArenaGuest.saved. vm_compute. reflexivity. Qed.",
        "Theorem profile :",
        f"  ArenaStamp.total [trial]={number(row['boot'])} /\\",
        f"  fold_left (fun n r=>n+clocks r) replies 0={number(row['guest'])}.",
        "Proof. vm_compute. now split. Qed.",
        "Theorem session b R : RouteScene.read b -> Connectivity.interpretation R ->",
        "  ArenaPanel.session b R trial replies.",
        "Proof. intros B H. exact (ArenaPanel.single _ _ B H _ _ (conj budget decision) turns). Qed.",
        "Theorem routed : ArenaPanel.released [trial] [replies].",
        "Proof. apply ArenaPanel.route.",
        "  - constructor; [exact (conj budget decision)|constructor].",
        "  - constructor; [exact turns|constructor]. Qed.",
        "End Certificate.",
    ]
    for theorem in ("budget", "decision", "turns", "profile", "session", "routed"):
        text.append(f"Print Assumptions {theorem}.")
    return "\n".join(text)+"\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--file", type=Path, default=os.getenv("CERT_INPUT") or None)
    parser.add_argument("--catalog", type=Path, default=os.getenv("CERT_CATALOG") or None)
    parser.add_argument("--count", type=int, default=os.getenv("CERT_COUNT") or None)
    parser.add_argument("--calls", default=os.getenv("CERT_CALLS") or "[]")
    args = parser.parse_args()
    if not args.file or (args.catalog is None) != (args.count is None):
        parser.error("provide a binary and optionally both a catalog and its object count")
    requests = json.loads(args.calls)
    if not isinstance(requests, list) or any(not isinstance(c, list) or not c for c in requests):
        parser.error("expected an array of nonempty arrays")
    code = args.file.read_bytes()
    catalog = args.catalog.read_bytes() if args.catalog else b""
    row = propose(code, args.count or 0, catalog, requests)
    OUT.mkdir(parents=True, exist_ok=True)
    target = OUT / "Candidate.v"
    generate.emit(target, render(row, OUT).encode())
    report = {k: v for k, v in row.items() if k not in ("module", "catalog")}
    report.update(sha256=sha256(code).hexdigest(), catalog_sha256=sha256(catalog).hexdigest(),
                  theorem_sha256=sha256(target.read_bytes()).hexdigest())
    target.with_suffix(".json").write_text(json.dumps(report, indent=2)+"\n")
    print("Proposed", row["kind"], "with", row["boot"], "boot and", row["guest"], "guest clocks")


if __name__ == "__main__":
    main()
