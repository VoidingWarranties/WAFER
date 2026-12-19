#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Maintain a readable index, with assumption reports for every cited lemma."""
import argparse
from pathlib import Path
import re


THEORIES = Path("formal/theories")
GUIDE = Path("docs/opcodes.md")
AUDIT = THEORIES / "BoardAudit.v"
ERRORS = [
    ("Return", "Leave.finish"),
    ("Unreachable instruction", "Pure.unreachable"),
    ("Integer division or remainder by zero", "DivControl.traps DivSpec.division"),
    ("Signed division overflow", "DivSpec.overflow DivSpec.division"),
    ("Invalid float truncation", "FloatTrunc.conversion"),
    ("Memory bounds", "MemoryInstruction.reject LinearOp.load LinearOp.write"),
    ("Absent table element", "TableClock.check_index TableClock.check_null CallSite.indirect"),
    ("Signature mismatch", "TableClock.check_type CallSite.indirect"),
    ("Encoding fault on a bad image", "Choice.forbidden BoardScope.admitted"),
    ("Embedding capacity failure", "Enter.enter Execution.progress GuestEffects.codes"),
    ("Bus fault or host refusal", "PhysicalState.fault GuardPort.failed External.answer"),
]
CORE = """BoardImage.routed BoardImage.outputs BoardImage.fetched BoardImage.trapped
BoardImage.results BoardImage.observed BoardImage.inverted
BoardReplay.history BoardReplay.powered BoardReplay.metal BoardReplay.opcodes
BoardScope.release BoardScope.exact BoardScope.classified BoardScope.arithmetic BoardScope.admitted
Choice.precise Choice.class Choice.listed Primitive.enumeration Primitive.unique Primitive.complete
Primitive.sound Primitive.progress Activation.progress Execution.progress Journey.productive
NumericCatalog.range NumericCatalog.sound NumericCatalog.retire OpcodeTyping.typing
ArithmeticTable.all_rows ArithmeticTable.codes GuestEffects.codes TreeEffects.replies
PanelSystem.sound ReleaseProof.sable MetalProof.routed LayoutInstance.hierarchical_lvs
Routed.powered_macro""".split()


def index():
    entries = {}

    def group(base, prefix, labels, theorem=None):
        for i, item in enumerate(labels.split()):
            if base+i in entries:
                raise ValueError("duplicate opcode")
            entries[base+i] = (prefix+item, theorem, None)

    group(0, "", "unreachable", "Pure.unreachable")
    group(1, "", "nop", "Pure.nop")
    group(2, "", "block loop", "Opening.nest")
    group(4, "", "if", "Opening.test")
    group(5, "", "else", "Delimiter.progress")
    group(11, "", "end", "Delimiter.progress")
    for i, (name, proof) in enumerate(zip(
            "br br_if br_table return call call_indirect".split(),
            "Depth.direct Depth.conditional Depth.table Depth.return_now CallSite.direct CallSite.indirect".split(),
            strict=True)):
        group(12+i, "", name, proof)
    group(26, "", "drop", "Pure.drop")
    group(27, "", "select", "Pure.select")
    group(32, "local.", "get", "Access.local")
    group(33, "local.", "set tee", "Access.assign")
    group(35, "global.", "get", "Access.global")
    group(36, "global.", "set", "Access.write")
    group(40, "", """i32.load i64.load f32.load f64.load i32.load8_s i32.load8_u
          i32.load16_s i32.load16_u i64.load8_s i64.load8_u i64.load16_s i64.load16_u
          i64.load32_s i64.load32_u""", "LinearOp.load")
    group(54, "", """i32.store i64.store f32.store f64.store i32.store8 i32.store16
          i64.store8 i64.store16 i64.store32""", "LinearOp.write")
    group(63, "memory.", "size", "LinearOp.size")
    group(64, "memory.", "grow", "LinearOp.grow")
    group(65, "", "i32.const i64.const", "Pure.integer")
    group(67, "", "f32.const f64.const", "Pure.float")
    for i, width in enumerate((32, 64)):
        group(69+11*i, f"i{width}.", "eqz eq ne lt_s lt_u gt_s gt_u le_s le_u ge_s ge_u")
        group(91+6*i, f"f{width}.", "eq ne lt gt le ge")
        group(103+18*i, f"i{width}.",
              "clz ctz popcnt add sub mul div_s div_u rem_s rem_u and or xor shl shr_s shr_u rotl rotr")
        group(139+14*i, f"f{width}.",
              "abs neg ceil floor trunc nearest sqrt add sub mul div min max copysign")
    group(167, "i32.", "wrap_i64 trunc_f32_s trunc_f32_u trunc_f64_s trunc_f64_u")
    group(172, "i64.", "extend_i32_s extend_i32_u trunc_f32_s trunc_f32_u trunc_f64_s trunc_f64_u")
    group(178, "f32.", "convert_i32_s convert_i32_u convert_i64_s convert_i64_u demote_f64")
    group(183, "f64.", "convert_i32_s convert_i32_u convert_i64_s convert_i64_u promote_f32")
    group(188, "", "i32.reinterpret_f32 i64.reinterpret_f64 f32.reinterpret_i32 f64.reinterpret_i64")
    table = (THEORIES/"ArithmeticTable.v").read_text()
    rows = re.findall(r"\(0x([a-f0-9]{2}), describe .*? (\d+)\)", table)
    proofs = re.findall(r"(?:one_arg|two_args) \((\w+\.\w+)", table)
    if [int(x, 16) for x, _ in rows] != list(range(69, 192)):
        raise ValueError("arithmetic table changed")
    for (op, cycles), proof in zip(rows, proofs, strict=True):
        code = int(op, 16)
        entries[code] = (entries[code][0], proof, cycles)
    if len(entries) != 172 or len({key for key, _, _ in entries.values()}) != 172:
        raise ValueError("expected 172 distinct MVP instructions and delimiters")
    return entries


def generate():
    names = set(CORE)

    def link(label):
        names.add(label)
        module, name = label.split(".")
        path = THEORIES / (module+".v")
        for i, line in enumerate(path.read_text().splitlines(), 1):
            if re.match(r"\s*(?:Theorem|Lemma|Corollary|Example)\s+"+name+r"\b", line):
                return f"[`{label}`](../{path}#L{i})"
        raise ValueError(f"missing declaration {label}")

    guide = [
        "# WebAssembly 1.0 coverage", "",
        "The board trace fetches exactly the 172 recognized bytes. " +
        link("BoardImage.routed") + " checks the 31,233 output samples against the same GDS as " +
        link("BoardScope.release") + ". " + link("BoardScope.classified") +
        " partitions the set into 11 control bytes and 161 primitive forms. " +
        link("Choice.precise") + " covers all 256 possible first bytes. " +
        link("BoardImage.observed") + " identifies the accepted write of 42 into value slot zero, "
        "the successful halt, four reset edges and the final trap.", "",
        "The instruction proofs quantify over operands and machine state. " +
        link("Activation.progress") + " uses the local rules under nested control contexts. " +
        link("Execution.progress") + " lifts them through the call stack. " +
        link("NumericCatalog.retire") + " connects a numeric table row to its WasmCert reduction. " +
        "The board trace is one physical witness.", "",
        "Run `make rocq-board` to rebuild the board certificate, check the theorem references and "
        "replay the proofs. The names in this guide are a reading aid. The kernel checks the opcodes "
        "and semantics in the linked declarations.", "",
        "## Halt codes", "",
        "Statuses 1–7 are Wasm traps. A valid guest on the specified standalone service "
        "can return, trap or exhaust a stack. " + link("BoardScope.admitted") +
        " rules out 8 and 10 for completed invocations under that contract. "
        "An external service can signal a host trap or transport fault. "
        "Boot refusal has its own codes and occurs before guest execution.", "",
        "| Status | Outcome | Proof |", "|---:|---|---|",
    ]
    for code, (label, refs) in enumerate(ERRORS):
        guide.append(f"| {code} | {label} | " + ", ".join(map(link, refs.split())) + " |")
    guide += ["", "## Instructions and delimiters", "",
              "Each numeric bound counts clocks from issue through the arithmetic Finish state. "
              "Operand fetch, stack transfers and external waits are separate. See "
              "[the arithmetic table](../formal/theories/ArithmeticTable.v) for the "
              "WasmCert constructors, widths and signedness. Other rows use the timing rules "
              "in the [proof guide](../formal/README.md).", "",
              "| Hex | Instruction | Local proof | Arithmetic clocks ≤ |", "|---|---|---|---:|"]
    for code, (name, lemma, limit) in sorted(index().items()):
        guide.append(f"| `{code:02x}` | `{name}` | {link(lemma)} | {limit or '—'} |")
    for name in names.copy():
        link(name)
    reports = ["(* SPDX-License-Identifier: Apache-2.0 *)",
               "(* Generated by formal/release/opcodes.py. *)",
               "From Sable Require Import BoardScope."]
    reports.extend(f"Print Assumptions {name}." for name in sorted(names))
    return {GUIDE: "\n".join(guide)+"\n", AUDIT: "\n".join(reports)+"\n"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    options = parser.parse_args()
    for path, data in generate().items():
        if options.write:
            path.write_text(data)
        if path.read_text() != data:
            raise SystemExit(f"review and regenerate {path}")
    print("Verified the declaration index for 172 bytes and 11 halt statuses")
