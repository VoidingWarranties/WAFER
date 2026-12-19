#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Replay all official binaries on the evaluator's fast store model.

Reconstruct the tests and frozen import catalogs independently of the
evaluator. Check every decoded word using the extracted receipt checker.
This is a differential storage test. The clock count is a prediction
from the proved path lengths, not a measurement of a pin simulation.
"""
import argparse
from collections import Counter
from dataclasses import asdict
import hashlib
import json
from pathlib import Path
import subprocess

import suite
from boot import confirm
from treeboot import BUDGET, EVALUATOR, PROGRAM, profile, proposal


def certificate(row, indexed=False):
    code = bytes.fromhex(row["module"])
    catalog = bytes.fromhex(row["catalog"])
    count = row["count"]
    output, stats = profile(code, count, catalog)
    if indexed:
        # A separate executable starts at the frozen bytes, using the
        # extracted data structures and its own collector. Give it the
        # exact budget. A single extra operation must fail.
        from tree_station import measure
        actual = measure(code, (count, catalog), fuel=stats.moves, timeout=None)
        if actual != dict(event="measure", moves=stats.moves, words=output,
                          active=704 * stats.moves + 242):
            raise ValueError("indexed service disagreed on operation count or words")
    proposed = proposal(code, output)
    checked = confirm(code, count, catalog, *proposed)
    if checked != row["code"] or checked != 1 + output[0]:
        raise ValueError(f"status disagreement: {checked} vs {row['code']}")
    if max(stats.depth, stats.nodes) > BUDGET:
        raise ValueError("unbounded store usage")
    return dict(code=checked, output=suite.sha(proposed[1] + proposed[2]), **asdict(stats))


def collected(paths):
    values = {}
    for path in paths:
        for line in path.read_bytes().splitlines():
            name, result = json.loads(line)
            if name in values:
                raise ValueError(f"duplicate measurement for {name}")
            values[name] = result
    return values


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--record", action="store_true", help="refresh reviewed storage measurements")
    mode.add_argument("--indexed", action="store_true", help="compare with the extracted controller too")
    mode.add_argument("--combine", nargs="+", type=Path, metavar="JSONL",
                      help="verify the complete union of disjoint recorded batches")
    parser.add_argument("--span", nargs=2, metavar=("FIRST", "LAST"),
                        help="compare an inclusive range of WAST filenames without the extension")
    args = parser.parse_args()
    if args.span and not args.indexed:
        parser.error("--span requires --indexed")
    if not __debug__:
        parser.error("enable Python assertions")
    table = suite.HERE / "tree.json"
    manifest = json.loads((suite.HERE / "manifest.json").read_bytes())
    raw = (suite.HERE / "hints.jsonl").read_bytes()
    assert suite.sha(raw) == manifest["hints"]
    assert subprocess.check_output(["wast2json", "--version"], text=True).strip() == manifest["wabt"]
    hints = dict(map(json.loads, raw.splitlines()))
    stats, results, largest = Counter(), Counter(), {}
    digest = hashlib.sha256()
    per_file = {}
    parts = collected(args.combine) if args.combine else None
    samples = suite.BUILD / ("indexed.jsonl" if args.indexed else "tree.jsonl")
    if args.combine:
        samples = suite.BUILD / "combined.jsonl"
    if args.span:
        first, last = args.span
        files = list(manifest["files"])
        if first not in files or last not in files or files.index(first) > files.index(last):
            parser.error("invalid script range")
        selected = set(files[files.index(first):files.index(last)+1])
        samples = suite.BUILD / f"indexed-{first}-{last}.jsonl"
        expected = collected([suite.HERE / "tree.jsonl"])
    samples.parent.mkdir(parents=True, exist_ok=True)
    with samples.open("wb") as stream:
        for key, info in manifest["files"].items():
            if args.span and key not in selected:
                continue
            src = args.core / (key + ".wast")
            assert suite.sha(src.read_bytes()) == info["source"], key
            rows = suite.expand(src, hints[key], stats)
            assert suite.sha(suite.encode(rows)) == info["sample"], key
            moves = 0
            for name, row in rows.items():
                try:
                    values = parts.pop(name) if parts is not None else certificate(row, indexed=args.indexed)
                    if args.span and values != expected[name]:
                        raise ValueError(f"indexed measurement changed for {name}")
                except Exception as exc:
                    raise RuntimeError(f"{key}:{row['line']} ({name})") from exc
                encoded = suite.encode([name, values])
                digest.update(encoded)
                stream.write(encoded)
                moves += values["moves"]
                results["collections"] += values["collections"]
                results[f"code_{values['code']}"] += 1
                for what in ("moves", "depth", "nodes", "collections"):
                    if what not in largest or values[what] > largest[what][1]:
                        largest[what] = [name, values[what]]
            per_file[key] = moves
            print(f"{key}.wast verified {len(rows)} binaries, {moves} store operations", flush=True)
            stream.flush()
    if args.span:
        print("Finished indexed batch", samples, stats["binaries"], "binaries")
        return
    if parts:
        raise ValueError(f"unexpected measurements for {sorted(parts)}")
    assert stats == Counter(manifest["totals"])
    for k in range(1, 7):
        assert results[f"code_{k}"] == stats[f"code_{k}"]
    count, total = stats["binaries"], sum(per_file.values())
    result = dict(evaluator=EVALUATOR, program=PROGRAM, budget=BUDGET,
                  measurements=digest.hexdigest(), binaries=count,
                  totals=dict(sorted(results.items())), largest=largest,
                  moves=total, active_clocks=704 * total + 242 * count, files=per_file)
    report = json.dumps(result, indent=2) + "\n"
    if args.record:
        table.write_text(report)
    else:
        assert table.read_text() == report, "storage profile changed"
    print("All receipts match", json.dumps({k: v for k, v in result.items() if k != "files"}))


if __name__ == "__main__":
    main()
