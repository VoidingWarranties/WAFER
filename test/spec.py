"""Run the WebAssembly/spec wg-1.0 core suite through the external pins."""
# SPDX-License-Identifier: Apache-2.0
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import argparse
import json
from pathlib import Path
import re
import struct
import subprocess
import sys

from run import Simulator
from wafer import (Module, Global, Function, Table, Memory, MVP, LinkError,
                   ValidationError, Trap, I32, I64, F32, F64)


def imports():
    spec = {"memory": Memory(1, 2), "table": Table(10, 20)}
    for ty, name, fmt in [(I32, "i32", "I"), (I64, "i64", "Q"),
                          (F32, "f32", "f"), (F64, "f64", "d")]:
        bits = struct.pack("<"+fmt, 666 if name.startswith("i") else 666.6)
        spec["global_"+name] = Global(ty, 0, int.from_bytes(bits, "little"))
    for name, args in [("", []), ("_i32", [I32]), ("_i64", [I64]),
                       ("_f32", [F32]), ("_f64", [F64]),
                       ("_i32_f32", [I32, F32]), ("_f64_f64", [F64, F64])]:
        spec["print"+name] = Function((bytes(args), b""), callback=lambda *args: None)
    return {"spectest": spec}


def compile_wast(path, directory):
    # Adapt the old WAST assertion and table-index syntax to WABT 1.0.36.
    def nan(m):
        width = "f64" if path.stem == "f64" or '"f64.' in m[2] else "f32"
        return f"(assert_return {m[2]} ({width}.const nan:{m[1]}))"
    text = re.sub(r"\(assert_return_(canonical|arithmetic)_nan (\(invoke .*\))\)",
                  nan, path.read_text())
    if path.stem == "elem":
        text = text.replace("(elem $t ", "(elem 0 ")
    directory.mkdir(parents=True, exist_ok=True)
    src = directory / path.name
    out = src.with_suffix(".json")
    src.write_text(text)
    subprocess.run(["wast2json", "--no-check", str(src), "-o", str(out)], check=True)
    return json.loads(out.read_text())["commands"]


def verify_value(result, expected):
    if not expected:
        assert result is None, result
        return
    value = expected[0]["value"]
    if value.startswith("nan:"):
        shift = 22 if expected[0]["type"] == "f32" else 51
        canonical = (0x1ff if shift == 22 else 0xfff) << shift
        assert result & canonical == canonical, hex(result)
        if value == "nan:canonical":
            assert not result & ((1 << shift)-1), hex(result)
    else:
        assert result == int(value), (result, value)


def step(sim, c, directory, registry, instances):
    ty = c["type"]
    if "filename" in c:
        path = directory / c["filename"]
        if ty in ("assert_invalid", "assert_malformed"):
            if c["module_type"] == "text":
                p = subprocess.run(["wat2wasm", *MVP, str(path), "-o", "/dev/null"],
                                   capture_output=True)
                assert p.returncode, "text accepted"
            else:
                try:
                    if sim.boot:
                        sim.instantiate(path, registry)
                    else:
                        Module(path, registry)
                except ValidationError as e:
                    if sim.boot:
                        from boot import Malformed, Invalid
                        assert isinstance(e, Malformed if ty == "assert_malformed" else Invalid), e
                    return
                raise AssertionError("binary accepted")
            return
        try:
            m = sim.instantiate(path, registry)
        except LinkError:
            if ty == "assert_unlinkable":
                return
            raise
        except Trap as e:
            if ty == "assert_uninstantiable" and e.code == 1:
                return
            raise
        assert ty == "module", "unexpected successful instantiation"
        instances[None] = instances[c.get("name")] = m
    elif ty == "register":
        registry[c["as"]] = instances[c.get("name")].exports
    else:
        action = c["action"]
        m = instances[action.get("module")]
        try:
            if action["type"] == "get":
                result = m.exports[action["field"]].value
            else:
                args = [int(v["value"]) for v in action["args"]]
                result = sim.invoke(m, action["field"], args)
        except Trap as e:
            if ty == "assert_exhaustion" and e.code == 9:
                return
            # The ABI groups the two table lookup faults and the two
            # float conversion faults. WAST sometimes appends a slot index.
            if ty == "assert_trap" and re.sub(r" [0-9]+$", "", c["text"]) in str(e):
                return
            raise
        if ty == "assert_return":
            verify_value(result, c["expected"])
        elif ty != "action":
            raise AssertionError(f"missing trap {result}")


class ProfiledTree(Simulator):
    """Accelerate the boot loop and keep the actual journal, start and guest."""

    def __init__(self, gates):
        super().__init__(seed=0x51a7, limit=500_000_000, gates=gates, checked_boot=True)
        self.storage = dict(inputs=0, moves=0, collections=0, max_depth=0, max_nodes=0)

    def prepare(self, sim, code, objects, catalog):
        import treeboot

        output, stats = treeboot.profile(code, len(objects), catalog)
        self.storage["inputs"] += 1
        self.storage["moves"] += stats.moves
        self.storage["collections"] += stats.collections
        self.storage["max_depth"] = max(self.storage["max_depth"], stats.depth)
        self.storage["max_nodes"] = max(self.storage["max_nodes"], stats.nodes)
        return treeboot.journal(code, objects, catalog, output, sim.checked_reports)

    def instantiate(self, binary, imports=None):
        from boot import Controller

        self.controller = Controller(self, self.prepare)
        return self.controller.instantiate(binary, imports)


def measure(files, name, gates, boot, checked, tree_profile):
    """All commands in a script share the registry, instances and host objects."""
    if tree_profile:
        sim = ProfiledTree(gates)
    else:
        sim = Simulator(seed=0x51a7, limit=2_000_000_000 if boot else 500_000_000,
                        gates=gates, boot=boot, checked_boot=checked)
    counts = Counter()
    summary = {}
    failures = 0
    for path in files:
        directory = Path("build") / name / path.stem
        registry, instances = imports(), {}
        commands = compile_wast(path, directory)
        failed = 0
        for c in commands:
            try:
                step(sim, c, directory, registry, instances)
                counts[c["type"]] += 1
            except Exception as e:
                failures += 1
                failed += 1
                if failed <= 5:
                    print(f"FAIL {path.name}:{c['line']} {c} {type(e).__name__} {e}")
                if c["type"] == "module":
                    break
        summary[path.name] = {"commands": len(commands), "failed": failed}
        print(f"{path.name}: {len(commands)} commands, {failed} failures", flush=True)
    report = dict(files=summary, passed=dict(counts), failures=failures,
                  clocks=sim.cycles, opcodes=sorted(sim.executed))
    if tree_profile:
        report.update(boot_store=sim.storage, guest_clocks=sim.cycles)
        if sim.storage["inputs"] != sum(sim.checked_reports):
            raise RuntimeError("Missing receipt for a profiled boot")
    elif boot:
        report.update(boot_clocks=sim.boot_cycles, boot_opcodes=sorted(sim.boot_executed),
                      guest_clocks=sim.cycles-sim.boot_cycles)
    if checked:
        report.update(checked_reports=sim.checked_reports[1:])
    return report


def combine(parts):
    """Combine independent scripts in input order, retaining high-water marks."""
    result = dict(files={}, passed=Counter(), failures=0, clocks=0, opcodes=[])
    for part in parts:
        if result["files"].keys() & part["files"].keys():
            raise ValueError("duplicate WG script")
        result["files"].update(part["files"])
        result["passed"].update(part["passed"])
        for key in ("failures", "clocks", "boot_clocks"):
            if key in part:
                result[key] = result.get(key, 0) + part[key]
        for key in ("opcodes", "boot_opcodes"):
            if key in part:
                result[key] = sorted(set(result.get(key, [])) | set(part[key]))
        if "boot_store" in part:
            storage = result.setdefault("boot_store", {})
            for key, value in part["boot_store"].items():
                old = storage.get(key, 0)
                storage[key] = max(old, value) if key.startswith("max_") else old + value
        if "guest_clocks" in part:
            result["guest_clocks"] = result.get("guest_clocks", 0) + part["guest_clocks"]
        if "checked_reports" in part:
            row = result.setdefault("checked_reports", [0] * 6)
            for i, value in enumerate(part["checked_reports"]):
                row[i] += value
    return result


def suite(files, full, gates=False, boot=False, checked=False, tree_profile=False, jobs=1):
    if not __debug__:
        raise RuntimeError("the conformance suite requires Python assertions")
    if jobs < 1 or len(set(p.stem for p in files)) != len(files):
        raise ValueError("use a positive worker count and distinct script names")
    name = ("gate-" if gates else "") + "spec"
    if tree_profile:
        name = "tree-" + name
        checked = True
    else:
        boot = boot or checked
        name = ("boot-" if boot else "") + name
        if checked:
            name = "checked-"+name
    options = name, gates, boot, checked, tree_profile
    if jobs == 1:
        report = measure(files, *options)
    else:
        # Start the long-running scripts first. Merge in the original order
        # so the sequential and parallel JSON encodings agree byte for byte.
        long_runs = {"memory_grow", "names", "br_table", "skip-stack-guard-page"}
        order = sorted(files, key=lambda path: path.stem not in long_runs)
        with ProcessPoolExecutor(max_workers=jobs) as workers:
            futures = {p: workers.submit(measure, [p], *options) for p in order}
            report = combine(futures[p].result() for p in files)
    opcodes = {0, 1, 2, 3, 4, 5, *range(11, 18), 26, 27, *range(32, 37), *range(40, 192)}
    counts = Counter(report["passed"])
    cycles, failures, executed = report["clocks"], report["failures"], set(report["opcodes"])
    print(counts, "cycles", cycles, "failures", failures)
    print(len(executed), "opcodes, missing", [hex(x) for x in sorted(opcodes-executed)])
    if tree_profile:
        print("Accelerated boot", report["boot_store"], "guest pin clocks", cycles)
    elif boot:
        print(report["boot_clocks"], "loader clocks,", report["guest_clocks"], "guest clocks")
    if checked:
        print("checked reports", sum(report["checked_reports"]), report["checked_reports"])
    if gates and failures == 0:
        print("Matched 24 gate and RTL output bits on", cycles, "rising edges")
    if full:
        Path(f"build/{name}-report.json").write_text(json.dumps(report, indent=2) + "\n")
        if len(report["files"]) != 73 or executed != opcodes or sum(counts.values()) != 19270:
            print("Incomplete wg-1.0 coverage. Check the suite revision and WABT version.")
            return 1
    return int(bool(failures))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1, help="concurrent, independent WG scripts")
    parser.add_argument("--gates", action="store_true", help="use the netlist built by make gate-sim")
    loaders = parser.add_mutually_exclusive_group()
    loaders.add_argument("--boot", action="store_true", help="run WAFER's loader through the pins")
    loaders.add_argument("--tree-profile", action="store_true",
                         help="accelerate tree boot, check receipts and clock the guest through the pins")
    parser.add_argument("--checked-boot", action="store_true",
                        help="also require the extracted checker before handoff")
    parser.add_argument("paths", type=Path, nargs="+", help="WG core directory or WAST files")
    options = parser.parse_args()
    paths = options.paths
    full = len(paths) == 1 and paths[0].is_dir()
    if full:
        paths = sorted(paths[0].glob("*.wast"))
    if not paths:
        sys.exit("supply the wg-1.0 test/core directory or individual .wast files")
    sys.exit(suite(paths, full, options.gates, options.boot, options.checked_boot,
                   options.tree_profile, options.jobs))
