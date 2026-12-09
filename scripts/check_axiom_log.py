#!/usr/bin/env python3
# Author: Benjamin Stanley Frohman
# SPDX-License-Identifier: Apache-2.0
"""Usage: check_axiom_log.py LOG AUDIT.lean [AUDIT.lean ...]

Every `#print axioms NAME` line of the audit files must have a report in LOG that lists only
propext, Classical.choice, Quot.sound (or states that NAME depends on no axioms). `sorryAx`, any other
axiom, a missing report, or an `error` in the log fails the check. The whole log is read.
"""
import re, sys
text = open(sys.argv[1], encoding="utf-8").read()
names = [l.split()[2] for f in sys.argv[2:] for l in open(f, encoding="utf-8") if l.startswith("#print axioms")]
allowed = {"propext", "Classical.choice", "Quot.sound"}
ok = len(names) > 0
no_axioms = 0
for n in names:
    m = re.search(r"'" + re.escape(n) + r"' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text)
    if not m:
        print(f"::error::no axiom report for {n}"); ok = False; continue
    axs = {a.strip() for a in (m.group(2) or "").replace("\n", " ").split(",") if a.strip()}
    if not axs: no_axioms += 1
    print(f"{n}: {sorted(axs)}")
    if axs - allowed:
        print(f"::error::{n} uses {sorted(axs - allowed)}"); ok = False
if "sorryAx" in text or re.search(r"\berror\b", text):
    print("::error::sorryAx or an error in the axiom output"); ok = False
print(f"{len(names)} theorems audited, {no_axioms} depend on no axioms at all")
sys.exit(0 if ok else 1)
