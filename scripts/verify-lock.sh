#!/usr/bin/env bash
# Author: Benjamin Stanley Frohman
# SPDX-License-Identifier: Apache-2.0
#
# Truth Gate: checks that the Lean development inhabits every locked paper_claim (LerayClay/Semantics.lean),
# that truth-gate.lock.json matches the sources and the paper, and that every theorem Section 3 of the paper
# states as Lean-checked has its own lock entry. Never edit Semantics.lean or the lock to make this pass.
# Exit 0 = pass, 1 = reject.
set -uo pipefail
cd "$(dirname "$0")/.."
reject() { echo "TRUTH GATE: REJECT $1"; exit 1; }
stage() { echo "== $1"; }
LOCK=truth-gate.lock.json; SEM=LerayClay/Semantics.lean
[ -f "$LOCK" ] || reject missing-lock
[ -f "$SEM" ] || reject missing-semantics

stage "static checks (independence, no rfl correspondence, provenance, completeness, hashes)"
python3 - "$LOCK" "$SEM" <<'PY' || exit 1
import hashlib, json, re, sys
lock = json.load(open(sys.argv[1], encoding="utf-8")); sem = open(sys.argv[2], encoding="utf-8").read()
def die(m): print("TRUTH GATE: REJECT " + m); sys.exit(1)
sha = lambda s: hashlib.sha256(s.encode()).hexdigest()
def block(kind, name):
    m = re.search(r"^(%s %s\b.*?)(?=^\S|\Z)" % (kind, re.escape(name)), sem, re.S | re.M)
    if not m: die("missing-%s-%s" % (kind, name))
    return m.group(1).rstrip() + "\n"
rm = re.search(r"-- BEGIN PAPER TRANSCRIPTION\n(.*?)-- END PAPER TRANSCRIPTION", sem, re.S)
if not rm: die("missing-paper-transcription-region")
region = rm.group(1)
code = re.sub(r"/-.*?-/", "", region, flags=re.S)
code = re.sub(r"--[^\n]*", "", code)
# the transcription is written in core vocabulary only: it may not mention the development
for bad in [r"formal_claim", r"\bV3\b", r"\bM3\b", r"LerayClay", r"lerayMultiplier", r"pressureSymbol", r"crossMat",
            r"NonzeroMode", r"DivFreeMode", r"NonzeroIntMode", r"IsEigenvalue", r"invNormSq", r"toVec", r"ofVec",
            r"toMat", r"intended_correspondence", r"\bSemantics\b", r"_locked"]:
    if re.search(bad, code): die("alias: paper transcription mentions %s" % bad)
if sha(region) != lock["transcriptionRegionSha256"]: die("hash-transcription-region")
paper = lock["paper"]
pbytes = open(paper["path"], "rb").read()
if hashlib.sha256(pbytes).hexdigest() != paper["sha256"]: die("paper-sha256-mismatch")
tex = pbytes.decode("utf-8")
flat = lambda s: re.sub(r"\s+", " ", s)
ids = set()
for e in lock["entries"]:
    i, n = e["id"], e["leanTheorem"].split(".")[-1]
    if i in ids: die("duplicate-id-" + i)
    ids.add(i)
    pc, fc = block("def", "paper_claim_" + i), block("def", "formal_claim_" + i)
    ic, tl = block("theorem", "intended_correspondence_" + i), block("theorem", n + "_locked")
    if not re.search(r"theorem intended_correspondence_%s\s*:\s*formal_claim_%s\s*↔\s*paper_claim_%s\s*:=" % (i, i, i), ic):
        die("correspondence-type-" + i)
    body = ic.split(":=", 1)[1]
    if re.search(r"\bIff\.rfl\b|^\s*rfl\s*$|by\s+rfl\b|by\s+exact\s+rfl\b|\bIff\.of_eq\b|⟨id, id⟩|Iff\.intro id id", body, re.M):
        die("rfl-correspondence-" + i)
    if "constructor" not in body: die("correspondence-not-two-directional-" + i)
    if not re.search(r"\(intended_correspondence_%s\)\.mp\s+LerayClay\.%s\b" % (i, re.escape(n)), tl):
        die("public-theorem-not-via-mp-" + i)
    if re.search(r"formal_claim", pc): die("alias-paper-claim-mentions-formal-" + i)
    if re.search(r"\bpaper_claim_%s\b" % i, fc): die("formal-claim-mentions-paper-claim-" + i)
    # the paper claim must not be the formal claim's text
    if flat(pc.split(":=", 1)[1]) == flat(fc.split(":=", 1)[1]): die("paper-claim-equals-formal-claim-" + i)
    if sha(pc) != e["paperClaimSha256"]: die("hash-paperClaim-" + i)
    if sha(fc) != e["formalClaimSha256"]: die("hash-formalClaim-" + i)
    if sha(ic) != e["correspondenceSha256"]: die("hash-correspondence-" + i)
    if sha(tl) != e["publicTheoremSha256"]: die("hash-publicTheorem-" + i)
    docm = re.search(r"/--((?:(?!-/).)*?)-/\s*\ndef paper_claim_%s\b" % i, sem, re.S)
    if not docm: die("missing-provenance-doc-" + i)
    doc = docm.group(1)
    if "@paper: " + paper["path"] not in doc: die("provenance-paper-" + i)
    if "@sha256: " + paper["sha256"] not in doc: die("provenance-sha-" + i)
    if not e["quotes"]: die("no-quote-" + i)
    for q in e["quotes"]:
        if '@quote: "%s"' % q not in doc: die("quote-not-in-Semantics-%s: %s" % (i, q))
        if q not in tex: die("quote-not-in-paper-%s: %s" % (i, q))
# completeness: every theorem named in the paper's list of formal theorem statements has its own entry
m = re.search(r"\\subsection\{The formal theorem statements\}(.*?)The remaining theorems in the package", tex, re.S)
if not m: die("paper-statement-list-not-found")
listed = [x for x in re.findall(r"\\lean\{([^}]*)\}", m.group(1))]
symbol = open("LerayClay/Symbol.lean", encoding="utf-8").read()
thms = set(re.findall(r"^theorem (\S+)", symbol, re.M))
claimed = [x for x in listed if x in thms]
locked = {e["leanTheorem"].split(".")[-1] for e in lock["entries"]}
missing = sorted(set(claimed) - locked)
if missing: die("paper-states-lean-checked-but-no-lock-entry: " + ", ".join(missing))
extra = sorted(locked - set(claimed))
if extra: die("lock-entry-not-stated-in-paper: " + ", ".join(extra))
print("static checks: PASS (%d entries; %d theorems stated in Section 3, all locked)" % (len(lock["entries"]), len(set(claimed))))
print("approval status: " + lock["approval"]["status"])
PY

stage "scan: sorry / admit / native_decide / axiom / unsafe / opaque / implemented_by"
if grep -nE '\bsorry\b|\badmit\b|native_decide|^\s*(private |protected )?axiom\b|\bunsafe\b|\bopaque\b|implemented_by' \
     LerayClay.lean LerayClay/*.lean; then reject forbidden-token; fi
echo "ok: none found"

stage "lake build"
lake build 2>&1 | tee /tmp/leray_lake_build.log
[ "${PIPESTATUS[0]}" -eq 0 ] || reject lake-build-failed
if grep -Eq "declaration uses 'sorry'|error:" /tmp/leray_lake_build.log; then reject lake-build-reported-error-or-sorry; fi

stage "axiom audit of every public theorem"
lake env lean LerayClay/AuditTruthGate.lean > /tmp/leray_truthgate_axioms.txt 2>&1 || { cat /tmp/leray_truthgate_axioms.txt; reject axiom-audit-failed; }
python3 - /tmp/leray_truthgate_axioms.txt "$LOCK" <<'PY' || reject nonstandard-axioms
import json, re, sys
text = open(sys.argv[1], encoding="utf-8").read()
lock = json.load(open(sys.argv[2], encoding="utf-8"))
ok = re.compile(r"depends on axioms: \[((propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*)?\]$|does not depend on any axioms$")
lines = []
for l in text.splitlines():
    if lines and l[:1].isspace(): lines[-1] += " " + l.strip()
    else: lines.append(l)
lines = [l for l in lines if l.strip()]
bad = [l for l in lines if not ok.search(l)]
names = {e["publicTheorem"] for e in lock["entries"]}
seen = {m.group(1) for l in lines for m in [re.match(r"'([^']+)' ", l)] if m}
print(f"axiom audit: {len(lines)} reports, {len(bad)} not a standard-axiom report")
for b in bad: print("BAD:", b)
if "sorryAx" in text: print("sorryAx present"); sys.exit(1)
if names - seen: print("missing reports for:", sorted(names - seen)); sys.exit(1)
sys.exit(1 if bad else 0)
PY
cat /tmp/leray_truthgate_axioms.txt | tail -3
echo "TRUTH GATE PASS at $(git rev-parse HEAD 2>/dev/null || echo unknown) toolchain $(cat lean-toolchain)"
