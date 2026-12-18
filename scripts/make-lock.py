#!/usr/bin/env python3
# Author: Benjamin Stanley Frohman
# SPDX-License-Identifier: Apache-2.0
"""Regenerate truth-gate.lock.json from LerayClay/Semantics.lean and scripts/lock-entries.json.

Changing a locked statement needs a reviewed change and a new lock (TRUTH_GATE.md).
"""
import hashlib, json, re, sys

SEM_PATH = "LerayClay/Semantics.lean"
PAPER = "paper/leray-clay-companion.tex"
sha = lambda b: hashlib.sha256(b).hexdigest()
sem = open(SEM_PATH, encoding="utf-8").read()


def block(kind, name):
    m = re.search(r"^(%s %s\b.*?)(?=^\S|\Z)" % (kind, re.escape(name)), sem, re.S | re.M)
    if not m:
        sys.exit("missing %s %s" % (kind, name))
    return m.group(1).rstrip() + "\n"


region = re.search(r"-- BEGIN PAPER TRANSCRIPTION\n(.*?)-- END PAPER TRANSCRIPTION", sem, re.S).group(1)
entries = json.load(open("scripts/lock-entries.json", encoding="utf-8"))
lock = {
    "schema": 2,
    "repo": "BenFrohman/leray-clay-companion",
    "toolchain": open("lean-toolchain").read().strip(),
    "semantics": SEM_PATH,
    "lockRecord": {
        "status": "LOCKED",
        "locked_by": "Benjamin Stanley Frohman",
        "orcid": "0009-0006-7068-3718",
        "basis": "Author's standing rule of 2026-11-24: a transcription is locked once the quoted paper statement matches its Lean theorem and the match is checked by the Lean kernel.",
        "note": "The kernel "
                "certifies only that the Lean development inhabits the locked, independently transcribed statements.",
    },
    "standard_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "paper": {"path": PAPER, "sha256": sha(open(PAPER, "rb").read()),
              "section": "Section 3 (What is Lean-checked), The formal theorem statements"},
    "transcriptionRegionSha256": sha(region.encode()),
    "entries": [],
}
for e in entries:
    i, n = e["id"], e["name"]
    lock["entries"].append({
        "id": i, "leanTheorem": "LerayClay." + n, "publicTheorem": "LerayClay.Semantics.%s_locked" % n,
        "quotes": e["quotes"],
        "paperClaimSha256": sha(block("def", "paper_claim_" + i).encode()),
        "formalClaimSha256": sha(block("def", "formal_claim_" + i).encode()),
        "correspondenceSha256": sha(block("theorem", "intended_correspondence_" + i).encode()),
        "publicTheoremSha256": sha(block("theorem", n + "_locked").encode()),
    })
json.dump(lock, open("truth-gate.lock.json", "w"), indent=2, ensure_ascii=False)
open("truth-gate.lock.json", "a").write("\n")
print("wrote truth-gate.lock.json with %d entries" % len(lock["entries"]))
