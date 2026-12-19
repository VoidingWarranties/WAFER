#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Emit concrete Rocq propositions with no trust in the replay hints."""
import argparse
import json
from pathlib import Path
import re
import struct


def emit(path, contents):
    if not path.exists() or path.read_bytes() != contents:
        path.write_bytes(contents)


def vector(values, render=str):
    parts = ["[" + ";".join(map(render, values[i:i+64])) + "]" for i in range(0, len(values), 64)]
    if not parts:
        return "[]"
    if len(parts) == 1:
        return parts[0]
    return "(List.concat [\n" + ";\n".join(parts) + "])"


def data(hex_string):
    return vector(bytes.fromhex(hex_string))


def unsigned(n, bits=64):
    if type(n) is not int or not 0 <= n < 2**bits:
        raise ValueError(f"expected an unsigned {bits}-bit integer")
    return str(n)


def label(text):
    if not re.fullmatch(r"[-a-zA-Z0-9_.]+", text):
        raise ValueError(f"unexpected label {text!r}")
    return text


def large_negative(row):
    # Over-approximate potential large indices. This only selects a proof
    # strategy. The full parser and validator are checked in either case.
    return (row["code"] in (2, 3) and not row["count"] and not row["catalog"] and
            re.search(b"[\x80-\xff]{3,}", bytes.fromhex(row["module"])) is not None)


def loader(samples, target):
    rows = [
        "From Sable Require Import RapidBoot Cut.",
        "From Coq Require Import List NArith ZArith Uint63.",
        'Declare ML Module "sable_data.words".',
        "Import ListNotations RapidBoot.",
        "Local Open Scope N_scope."
    ]
    vectors = {}
    special = any(large_negative(row) for _, row in samples)
    if special:
        rows.append("From Sable Require Import RapidReject.")

    def blob(hex_string):
        if len(hex_string) <= 64 or special:
            return data(hex_string)
        if hex_string not in vectors:
            label = f"blob_{len(vectors)}"
            file = target.with_suffix(f".{label}.bin")
            values = bytes.fromhex(hex_string)
            emit(file, struct.pack(f"<{len(values)}Q", *values))
            rows.extend([
                f'SableWords words_{label} "{file}".',
                f'Definition {label} := Cut.as_list (fun i => Z.to_N (Uint63.to_Z i)) words_{label}.',
            ])
            vectors[hex_string] = label
        return vectors[hex_string]

    names = []
    for i, (file, row) in enumerate(samples):
        names.append(f"example_{i}")
        rows.extend([
            f"(* {label(file)}, line {unsigned(row['line'])}, {label(row['kind'])} *)",
            f"Definition {names[-1]} := Input {blob(row['module'])} {unsigned(row['count'], 32)}",
            f"  {blob(row['catalog'])} {unsigned(row['clocks'])} {unsigned(row['code'])}."
        ])
        if special:
            rows.append(f"Example replayed_{i} : verified {names[-1]}.")
            if large_negative(row):
                reason = "BadBytes" if row["code"] == 2 else "Invalid"
                rows.append(f"Proof. apply (RapidReject.confirm _ _ Install.{reason}). lazy. reflexivity.")
            else:
                rows.append("Proof. apply certify.")
            rows.append("  Time vm_compute. reflexivity. Time Qed.")
    rows.append("Definition inputs : list example := " + vector(names) + ".")
    rows.append("Theorem checked : List.Forall verified inputs.")
    if special:
        rows.append("Proof.")
        rows.extend(f"  constructor; [exact replayed_{i}|]." for i in range(len(names)))
        rows.append("  constructor. Qed.")
    else:
        rows.append("Proof. apply verify. Time vm_compute. reflexivity. Time Qed.")
    return "\n".join(rows) + "\n"


def observed(call):
    args = vector(call["args"], unsigned)
    if call["name"] is None:
        if call["args"]:
            raise ValueError("start takes no arguments")
        key = "None"
    else:
        key = f"(Some ({data(call['name'])},{args}))"
    value = "None" if call["value"] is None else f"(Some {unsigned(call['value'])})"
    clocks, status = unsigned(call["clocks"]), unsigned(call["status"], 8)
    return f"\n  (* {unsigned(call['line'])} *) Seen {key} {clocks} {status} {value}"


def guests(samples, proof=None):
    rows = [
        "From Sable Require Import RapidCalls.",
        "From Coq Require Import List NArith.",
        "Import ListNotations RapidCalls.",
        "Local Open Scope N_scope.",
    ]
    if proof:
        rows.append(f"From Corpus Require {label(proof)}.")
    prefix = proof + "." if proof else ""
    names = []
    for i, (file, row) in enumerate(samples):
        body = row["calls"]
        if not body:
            names.append("[]")
            continue
        names.append(f"case_{i}")
        rows.extend([
            f"(* {label(file)} *)",
            f"Definition {names[-1]} : list observation := {vector(body, observed)}."
        ])
    rows.extend([
        "Definition sessions : list (list observation) := " + vector(names) + ".",
        f"Theorem conversations : List.Forall2 claim {prefix}inputs sessions.",
        f"Proof. apply RapidCalls.verify. exact {prefix}checked. Time vm_compute. reflexivity. Time Qed."
    ])
    return "\n".join(rows) + "\n"


def write(samples, target, *, proof=None, combined=False):
    if not re.fullmatch(r"[a-zA-Z0-9_./-]+\.v", str(target)):
        raise ValueError("use a simple output path ending in .v")
    if not samples:
        raise ValueError("empty certificate")
    target.parent.mkdir(parents=True, exist_ok=True)
    source = "" if proof else loader(samples, target)
    if proof or combined:
        source += guests(samples, proof)
    emit(target, source.encode())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("files", type=Path, nargs="+")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--proof", help="name of the loader proof for the same inputs")
    group.add_argument("--combined", action="store_true", help="check loader and calls together")
    args = parser.parse_args()
    samples = [(key, row) for file in args.files for key, row in json.loads(file.read_bytes()).items()]
    write(samples, args.output, proof=args.proof, combined=args.combined)


if __name__ == "__main__":
    main()
