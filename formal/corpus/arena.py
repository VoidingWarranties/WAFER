#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Reconstruct and check the finite-heap certificates from the original WG inputs."""
import argparse
from collections import Counter
import gzip
import json
import os
from pathlib import Path
import resource
import struct
import subprocess
import time

import generate
import suite
import visits


OUT = Path("build/arena")
META = suite.HERE / "arena.json"
LOAD = ["-Q", "build/rocq/WAFER", "WAFER", "-Q", str(OUT), "Profile"]
FULL = ["-R", "build/rocq/deps/koika/coq", "Koika",
        "-R", "build/rocq/deps/wasm/theories", "Wasm", *LOAD]
THEOREMS = [
    "ArenaWord.plus", "ArenaHeap.append", "ArenaMark.complete", "ArenaCopy.correct",
    "ArenaSeed.rom", "ArenaSeed.assembled", "ArenaFlow.bounded", "ArenaLink.enough",
    "ArenaAlloc.applied", "ArenaFetch.issued", "ArenaReturn.issued",
    "ArenaProof.once", "ArenaProof.many", "ArenaProof.bounded",
    "ArenaStamp.exact", "ArenaStamp.mutations", "ArenaStamp.verified",
    "ArenaTrial.image", "ArenaTrial.expected", "ArenaTrial.decision", "ArenaTrial.within",
    "ArenaTrial.classified", "ArenaTrial.replay", "ArenaTrial.route",
    "TreeQuota.certified", "TreeTerminal.fair", "TreeResult.result", "TreeStage.exact",
    "PanelStartup.same", "PanelBoot.contiguous", "ReleaseProof.wafer",
    "ArenaGuest.continues", "ArenaGuest.replay", "ArenaGuest.verify",
    "ArenaPanel.accept_run", "ArenaPanel.reject_run", "ArenaPanel.single",
    "ArenaPanel.route", "PanelSystem.sound", "PanelSchedule.replay",
]


def program(group, records, counters):
    prefix = "Time" + generate.label(group)
    text = ["From WAFER Require Import ArenaStamp.",
            "From Coq Require Import List NArith ZArith Uint63.",
            'Declare ML Module "wafer_data.words".',
            "Import ListNotations ArenaStamp.",
            "Local Open Scope N_scope."]
    vectors, digests = {}, {}

    def data(s):
        if len(s) <= 64 or group == "wide":
            return generate.data(s)
        if s not in vectors:
            name = "blob_" + str(len(vectors))
            file = OUT / (prefix+"."+name+".bin")
            raw = bytes.fromhex(s)
            blob = struct.pack(f"<{len(raw)}Q", *raw)
            digests[file.name] = suite.sha(blob)
            generate.emit(file, blob)
            text.extend([f'WAFERWords raw_{name} "{file}".',
                         f"Definition {name} := ArenaStamp.blob raw_{name}."])
            vectors[s] = name
        return vectors[s]

    labels = []
    moves = 0
    for i, (name, row) in enumerate(records):
        measurement = counters[name]
        assert row["code"] == measurement["code"]
        k = generate.unsigned(measurement["moves"])
        # Scratch space for proof computation. The reference quota
        # and collection policy are fixed by ArenaProof.bounded.
        width = 1 << max(17, measurement["nodes"].bit_length())
        assert width <= 1048576
        labels.append(f"sample_{i}")
        source = data(row["module"])
        catalog = data(row["catalog"])
        count = generate.unsigned(row["count"], 32)
        verdict = generate.unsigned(row["code"], 8)
        text.extend([f"(* {generate.label(name)} at source line {generate.unsigned(row['line'])} *)",
                     f"Definition {labels[-1]} := Input {source} {count} {catalog}",
                     f"  {verdict} {k} {width}%uint63."])
        moves += int(k)
    text.extend(["Definition inputs : list sample := " + generate.vector(labels) + ".",
                 "Theorem checked : List.Forall timed inputs.",
                 "Proof. apply verified. Time vm_compute. reflexivity. Time Qed."])
    body = ("\n".join(text)+"\n").encode()
    generate.emit(OUT / (prefix+".v"), body)
    return dict(source=suite.sha(body), blobs=suite.sha(suite.encode(digests)),
                count=len(records), moves=moves)


def conclusion(groups, profile):
    # Keep the expensive timing proofs separate. Wide out-of-range
    # indices must be rejected before eager conversion to unary naturals.
    text = ["From WAFER Require Import ArenaTrial.",
            "From Profile Require " + " ".join("Time"+g for g in groups) + ".",
            "From Coq Require Import List NArith Bool.",
            "Import ListNotations.",
            "Local Open Scope N_scope."]
    for group, meta in groups.items():
        prefix = "Time"+group
        text.append(f"Theorem verified_{group}: Forall ArenaTrial.checked {prefix}.inputs.")
        if group == "wide":
            text.extend(["Proof.", f"  apply ArenaTrial.batch. exact {prefix}.checked."])
            text.extend(["  constructor. lazy. reflexivity."] * meta["count"])
            text.append("  constructor. Time Qed.")
        else:
            text.extend([f"Proof. apply ArenaTrial.certify. exact {prefix}.checked.",
                         "  Time vm_compute. reflexivity. Time Qed."])
    text.append("Definition cases :=\n  " + " ++\n  ".join("Time"+g+".inputs" for g in groups) + ".")
    text.extend(["Theorem verified : Forall ArenaTrial.checked cases.", "Proof. unfold cases."])
    for group in list(groups)[:-1]:
        text.append(f"  apply Forall_app. split. exact verified_{group}.")
    text.append(f"  exact verified_{list(groups)[-1]}. Qed.")
    text.extend(["Definition count k := List.length (filter (fun t=>ArenaStamp.verdict t=?k) cases).",
                 "Theorem inventory :",
                 f"  List.length cases={generate.unsigned(profile['binaries'])}%nat /\\",
                 f"  ArenaStamp.total cases={generate.unsigned(profile['active_clocks'])} /\\"])
    text.append(" /\\\n".join(f"  count {i}={generate.unsigned(profile['totals'][f'code_{i}'])}%nat"
                              for i in range(1, 6)) + ".")
    text.extend(["Proof. vm_compute. now repeat split. Qed.",
                 "Theorem routed : ArenaTrial.released cases.",
                 "Proof. exact (ArenaTrial.route cases verified). Qed."])
    body = ("\n".join(text)+"\n").encode()
    generate.emit(OUT / "Verdicts.v", body)
    return suite.sha(body)


def rebuild(core, record):
    assert subprocess.check_output(["wast2json", "--version"], text=True).strip() == "1.0.36"
    OUT.mkdir(parents=True, exist_ok=True)
    raw = (suite.HERE / "tree.jsonl").read_bytes()
    profile = json.loads((suite.HERE / "tree.json").read_text())
    assert suite.sha(raw) == profile["measurements"]
    assert suite.sha(Path("boot/prepare.rom").read_bytes()) == profile["program"]
    assert suite.sha(Path("boot/eval.wasm").read_bytes()) == profile["evaluator"]
    counters = dict(map(json.loads, raw.splitlines()))
    source = (suite.HERE / "manifest.json").read_bytes()
    manifest = json.loads(source)
    hints = (suite.HERE / "hints.jsonl").read_bytes()
    assert suite.sha(hints) == manifest["hints"]
    assert {p.stem for p in core.glob("*.wast")} == set(manifest["files"])
    packed = dict(map(json.loads, hints.splitlines()))
    data, stats = {}, Counter()
    for key, info in manifest["files"].items():
        file = core / (key+".wast")
        assert suite.sha(file.read_bytes()) == info["source"]
        cases = data[key] = suite.expand(file, packed[key], stats)
        assert suite.sha(suite.encode(cases)) == info["sample"]
    assert stats == Counter(manifest["totals"])
    assert list(counters) == [name for rows in data.values() for name in rows]
    groups, totals = {}, Counter()
    digest, proposals = visits.hosted(core, data)
    for key, samples in suite.split(manifest["files"], data).items():
        assert suite.sha(suite.encode([k for k, _ in samples])) == manifest["shards"][key]["order"]
        groups[key] = program(key, samples, counters)
        transcript, checked = visits.source(OUT, key, samples, proposals)
        groups[key].update(guests=transcript, clocks=checked["clocks"])
        totals.update(checked)
    assert sum(item["count"] for item in groups.values()) == profile["binaries"] == 2527
    assert sum(item["moves"] for item in groups.values()) == profile["moves"]
    assert profile["active_clocks"] == 242 * profile["binaries"] + 704 * profile["moves"]
    summary = dict(source=suite.sha(source), measurements=profile["measurements"],
                   program=profile["program"], evaluator=profile["evaluator"],
                   groups=groups, conclusion=conclusion(groups, profile),
                   hosted=digest, observations=totals, sessions=visits.bind(OUT, groups, totals))
    report = json.dumps(summary, indent=2) + "\n"
    if record:
        META.write_text(report)
    assert META.read_text() == report, "finite-heap certificates changed"
    print("Reconstructed", len(groups), "groups with", profile["moves"], "operations", flush=True)
    return groups


def compile_one(key, light=False):
    start = time.monotonic()
    log = OUT / (key+".log")
    print("Compiling", key, flush=True)
    cmd = ["coqc", "-q", "-noglob", "-w", "-abstract-large-number,-notation-overridden",
           *(LOAD if light else FULL),
           str(log.with_suffix(".v"))]
    with log.open("wb") as handle:
        p = subprocess.run(cmd, stdout=handle, stderr=subprocess.STDOUT)
    if p.returncode:
        raise RuntimeError(f"{key} exited with {p.returncode}\n{log.read_text()[-1200:]}")
    print("Checked", key, "in", round(time.monotonic()-start), "seconds", flush=True)


def audit(groups):
    targets = [*THEOREMS, *("Time"+g+".checked" for g in groups),
               *("Visit"+g+".verified" for g in groups),
               "Verdicts.inventory", "Verdicts.verified", "Verdicts.routed",
               "Scenario.inventory", "Scenario.verified", "Scenario.routed"]
    lines = ["From WAFER Require Import ArenaPanel.",
             "From Profile Require Verdicts Scenario " +
             " ".join("Time"+g+" Visit"+g for g in groups) + "."]
    source = OUT / "Inspect.v"
    lines.extend(f"Print Assumptions {name}." for name in targets)
    generate.emit(source, ("\n".join(lines)+"\n").encode())
    log = OUT / "assumptions.log"
    with log.open("wb") as handle:
        subprocess.run(["coqc", "-q", "-w", "-notation-overridden", "-noglob", *FULL, str(source)],
                       stdout=handle, check=True)
    subprocess.run(["python3", "formal/scripts/assumptions.py", "formal/corpus/assumptions.txt",
                    str(log), str(len(targets))], check=True)


def replay(groups):
    start = time.monotonic()
    log = OUT / "replay.log.gz"
    command = ["coqchk", "-bytecode-compiler", "yes", *FULL, "Profile.Scenario"]
    remaining = {"Profile.Time"+g+".checked" for g in groups}
    remaining.update("Profile.Visit"+g+".verified" for g in groups)
    remaining.update({"Profile.Verdicts.verified", "Profile.Verdicts.routed",
                      "Profile.Verdicts.inventory", "WAFER.ReleaseProof.ReleaseProof.wafer",
                      "Profile.Scenario.inventory", "Profile.Scenario.routed", "Profile.Scenario.verified",
                      "WAFER.ArenaPanel.ArenaPanel.single", "WAFER.ArenaGuest.ArenaGuest.replay",
                      "WAFER.ArenaTrial.ArenaTrial.replay", "WAFER.ArenaProof.ArenaProof.bounded"})
    with gzip.open(log, "wb", compresslevel=1) as output, subprocess.Popen(
            command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as p:
        for line in p.stdout:
            output.write(line)
            if b"checking cst:" in line:
                name = line.strip().split(b":", 1)[1].decode()
                if name in remaining:
                    print("Replaying", name, flush=True)
                    remaining.remove(name)
        rc = p.wait()
    if rc or remaining:
        raise RuntimeError(f"coqchk exit {rc}, unchecked {sorted(remaining)}, inspect {log}")
    print("Replayed all timing and verdict proofs in", round(time.monotonic()-start), "seconds")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path)
    parser.add_argument("groups", nargs="*")
    parser.add_argument("--record", action="store_true")
    parser.add_argument("--generate", action="store_true")
    parser.add_argument("--stage", choices=["build", "guests", "verdicts", "sessions", "audit", "replay", "all"],
                        default="build")
    args = parser.parse_intermixed_args()
    if not __debug__:
        parser.error("enable Python assertions")
    _, hard = resource.getrlimit(resource.RLIMIT_STACK)
    resource.setrlimit(resource.RLIMIT_STACK, (min(268435456, hard) if hard > 0 else 268435456, hard))
    os.environ["OCAMLPATH"] = str(Path("build/rocq/plugins").resolve())+":"+os.getenv("OCAMLPATH", "")
    os.environ.setdefault("OCAMLRUNPARAM", "o=28,O=78,s=2M,l=67108864")
    groups = rebuild(args.core, args.record)
    selected = args.groups or list(groups)
    if set(selected)-groups.keys() or len(set(selected)) != len(selected):
        parser.error("unknown or repeated group")
    if args.groups and args.stage not in ("build", "guests"):
        parser.error("select individual groups only for the build or guests stages")
    if args.generate:
        return
    if args.stage in ("build", "all"):
        for group in selected:
            compile_one("Time"+group, light=True)
    if args.stage in ("guests", "all"):
        for group in selected:
            compile_one("Visit"+group)
    if args.stage in ("verdicts", "all"):
        compile_one("Verdicts")
    if args.stage in ("sessions", "all"):
        compile_one("Scenario")
    if args.stage in ("audit", "all"):
        audit(groups)
    if args.stage in ("replay", "all"):
        replay(groups)


if __name__ == "__main__":
    main()
