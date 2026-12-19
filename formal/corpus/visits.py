# SPDX-License-Identifier: Apache-2.0
"""Construct the guest workload that continues each checked evaluator boot."""
from collections import Counter
import json

import generate
import host_suite
import suite


def hosted(core, data):
    path = suite.HERE / "hosted.json"
    digest = suite.sha(path.read_bytes())
    index = json.loads((suite.HERE / "hosted-manifest.json").read_text())
    assert digest == index["proposals"]
    assert index["corpus"] == suite.sha((suite.HERE / "manifest.json").read_bytes())
    raw = json.loads(path.read_text())
    proposals = raw["proposals"]
    mentioned = set()
    counts = Counter()
    for key, rows in data.items():
        for name, commands in host_suite.batches(core/(key+".wast"), rows, counts).items():
            host_suite.verify(rows[name], commands, proposals[name], counts)
            mentioned.add(name)
    assert mentioned == set(proposals) and counts == Counter(raw["counts"])
    return digest, proposals


def event(values):
    def item(pair):
        return f"({generate.unsigned(pair[0], 8)},{generate.unsigned(pair[1])})"
    return generate.vector(values, item)


def turns(row):
    def render(call):
        args = row.get("history", [])[:call.get("callbacks", 0)]
        return generate.observed(call) + " " + generate.vector(args, event)
    return generate.vector(row["calls"], render)


def source(out, key, samples, proposals):
    group = generate.label(key)
    lines = ["From Sable Require Import ArenaGuest.",
             f"From Profile Require Time{group}.",
             "From Coq Require Import List NArith.",
             "Import ListNotations EchoCheck.", "Local Open Scope N_scope."]
    counts, names = Counter(), []
    for i, (name, row) in enumerate(samples):
        assert (name in proposals) == bool(row["count"])
        transcript = proposals.get(name, row)
        cs = transcript["calls"]
        assert not cs or row["code"] == 1
        if not cs:
            names.append("[]")
            continue
        names.append(f"case_{i}")
        lines.extend([f"(* {generate.label(name)} *)",
                      f"Definition case_{i} : list observation := {turns(transcript)}."])
        counts["callbacks"] += len(transcript.get("history", []))
        for call in cs:
            counts["starts" if call["name"] is None else "invocations"] += 1
            counts["clocks"] += call["clocks"]
            status = call["status"]
            assert status <= 7 or status == 9
            counts[f"status_{status}"] += 1
    lines.extend(["Definition replies : list (list observation) := " + generate.vector(names) + ".",
                  f"Theorem verified : Forall2 ArenaGuest.record Time{group}.inputs replies.",
                  "Proof. apply ArenaGuest.verify. Time vm_compute. reflexivity. Time Qed."])
    body = ("\n".join(lines)+"\n").encode()
    generate.emit(out / ("Visit"+group+".v"), body)
    return suite.sha(body), counts


def bind(out, groups, counts):
    assert (counts["starts"], counts["invocations"], counts["clocks"], counts["callbacks"],
            counts["status_9"]) == (7, 16213, 620481293, 17, 15)
    lines = ["From Sable Require Import ArenaPanel.",
             "From Profile Require Verdicts " + " ".join("Visit"+g for g in groups) + ".",
             "From Coq Require Import List NArith.",
             "Import ListNotations.",
             "Local Open Scope N_scope.",
             "Definition replies :=\n  " + " ++\n  ".join("Visit"+g+".replies" for g in groups) + ".",
             "Theorem verified : Forall2 ArenaGuest.record Verdicts.cases replies.",
             "Proof. unfold Verdicts.cases,replies."]
    for group in list(groups)[:-1]:
        lines.append(f"  apply Forall2_app. exact Visit{group}.verified.")
    lines.extend([f"  exact Visit{list(groups)[-1]}.verified. Qed.",
                  "Definition count f:=fold_left (fun n rs=>fold_left (fun k r=>k+f r) rs n) replies 0.",
                  "Definition history (rs:list EchoCheck.observation):=",
                  "  match rev rs with []=>0|r::_=>N.of_nat (List.length (EchoCheck.calls r)) end.",
                  "Definition status s:=count (fun r=>if EchoCheck.status r=?s then 1 else 0).",
                  "Theorem inventory :",
                  f"  count EchoCheck.clocks={counts['clocks']} /\\",
                  "  count (fun r=>match EchoCheck.input r with None=>1|_=>0 end)=7 /\\",
                  "  count (fun r=>match EchoCheck.input r with Some _=>1|_=>0 end)=16213 /\\",
                  "  fold_left (fun k rs=>k+history rs) replies 0=17 /\\",
                  " /\\\n".join(f"  status {s}={counts[f'status_{s}']}" for s in range(11)) + ".",
                  "Proof. vm_compute. now repeat split. Qed.",
                  "Theorem routed : ArenaPanel.released Verdicts.cases replies.",
                  "Proof. exact (ArenaPanel.route _ _ Verdicts.verified verified). Qed."])
    body = ("\n".join(lines)+"\n").encode()
    generate.emit(out / "Scenario.v", body)
    return suite.sha(body)
