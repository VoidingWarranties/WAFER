#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compile and independently replay the indexed WG 1.0 certificates."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import resource
import subprocess
import time


BUILD = Path("build/corpus")
PROOFS = BUILD / "proofs"
LOGS = BUILD / "logs"
LOAD = ["-R", "build/rocq/deps/koika/coq", "Koika",
        "-R", "build/rocq/deps/wasm/theories", "Wasm",
        "-Q", "build/rocq/Sable", "Sable", "-Q", str(PROOFS), "Corpus"]
COQC = ["coqc", "-q", "-noglob", "-w", "-notation-overridden,-abstract-large-number"] + LOAD


def check_source(name, info):
    def check(what, data):
        if sha256(data).hexdigest() != info[what]:
            raise ValueError(f"changed {what} for {name}, reconstruct with suite.py")
    check("loader", (PROOFS / ("WG"+name+".v")).read_bytes())
    check("calls", (PROOFS / ("Calls"+name+".v")).read_bytes())
    files = sorted(PROOFS.glob("WG"+name+".blob_*.bin"))
    blobs = {p.name: sha256(p.read_bytes()).hexdigest() for p in files}
    check("arrays", (json.dumps(blobs, separators=(",", ":"))+"\n").encode())


def compile_module(label):
    start = time.monotonic()
    log = LOGS / (label+".log")
    print("Compiling", label, flush=True)
    with log.open("wb") as handle:
        p = subprocess.run(COQC + [str(PROOFS / (label+".v"))], stdout=handle, stderr=subprocess.STDOUT)
    if p.returncode:
        raise RuntimeError(f"{label} exited with {p.returncode}\n{log.read_text()[-1200:]}")
    print("Compiled", label, "in", round(time.monotonic()-start), "seconds", flush=True)


def audit(names):
    imports = " ".join(prefix + n for n in names for prefix in ("WG", "Calls"))
    script = [f"From Corpus Require {imports}."]
    for n in names:
        script.append(f"Print Assumptions WG{n}.checked.")
        script.append(f"Print Assumptions Calls{n}.conversations.")
    src = PROOFS / "Inspect.v"
    src.write_text("\n".join(script)+"\n")
    report = LOGS / "assumptions.log"
    with report.open("wb") as handle:
        subprocess.run(COQC + [str(src)], stdout=handle, check=True)
    subprocess.run(["python3", "formal/scripts/assumptions.py", "formal/corpus/assumptions.txt",
                    str(report), str(len(names)*2)], check=True)


def replay(names):
    label = names[0]+"-"+names[-1]
    log = LOGS / ("replay-"+label+".log.gz")
    modules = ["Corpus."+prefix+n for n in names for prefix in ("WG", "Calls")]
    print("Replaying", *modules, flush=True)
    start = time.monotonic()
    command = ["coqchk", "-bytecode-compiler", "yes"] + LOAD + modules
    remaining = {"Corpus.WG"+n+".checked" for n in names}
    remaining.update("Corpus.Calls"+n+".conversations" for n in names)
    with gzip.open(log, "wb", compresslevel=1) as output, subprocess.Popen(
            command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as p:
        for line in p.stdout:
            output.write(line)
            if b"checking cst:Corpus." in line:
                remaining.discard(line.strip().split(b":", 1)[1].decode())
        rc = p.wait()
    if rc or remaining:
        raise RuntimeError(f"coqchk exit {rc}, unchecked {sorted(remaining)}, inspect {log}")
    print("Replayed", *names, "in", round(time.monotonic()-start), "seconds", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--stage", choices=["build", "calls", "audit", "replay", "all"], default="all")
    parser.add_argument("groups", nargs="*")
    args = parser.parse_args()
    os.environ.setdefault("OCAMLRUNPARAM", "o=32,O=88,s=2M,l=67108864")
    os.environ["OCAMLPATH"] = str(Path("build/rocq/plugins").absolute()) + ":" + os.getenv("OCAMLPATH", "")
    _, cap = resource.getrlimit(resource.RLIMIT_STACK)
    resource.setrlimit(resource.RLIMIT_STACK, (256*2**20 if cap == resource.RLIM_INFINITY else cap, cap))
    LOGS.mkdir(exist_ok=True)
    summary = json.loads(Path("formal/corpus/manifest.json").read_text())
    shards = summary["shards"]
    names = args.groups or list(shards)
    if len(set(names)) != len(names) or set(names)-shards.keys():
        parser.error("expected distinct groups from manifest.json")
    for name in names:
        check_source(name, shards[name])

    def build(n):
        if args.stage != "calls":
            compile_module("WG"+n)
        compile_module("Calls"+n)

    if args.stage in ("all", "build", "calls"):
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            list(pool.map(build, names))
    if args.stage in ("all", "audit"):
        audit(names)
    if args.stage in ("all", "replay"):
        replay(names)


if __name__ == "__main__":
    main()
