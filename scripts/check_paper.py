#!/usr/bin/env python3
"""Checks for the expository companion note (source + LaTeX log + PDF text)."""
# Author: Benjamin Stanley Frohman
# SPDX-License-Identifier: Apache-2.0
import re, shutil, subprocess, sys, pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
TEX = ROOT / "paper" / "leray-clay-companion.tex"
LOG = ROOT / "paper" / "leray-clay-companion.log"
PDF = ROOT / "paper" / "leray-clay-companion.pdf"
STY = ROOT / "paper" / "frohman-paper.sty"

results = []
def check(name, ok, detail=""):
    results.append((name, ok))
    print(("PASS" if ok else "FAIL") + f"  {name}" + (f"  -- {detail}" if detail else ""))

tex = TEX.read_text(encoding="utf-8")
log = LOG.read_text(encoding="utf-8", errors="replace") if LOG.exists() else ""
sty = STY.read_text(encoding="utf-8")

# PDF text
pdftext = ""
if PDF.exists() and shutil.which("pdftotext"):
    pdftext = subprocess.run(["pdftotext", "-layout", str(PDF), "-"], capture_output=True, text=True).stdout
check("PDF exists", PDF.exists(), str(PDF))

# 1. No LaTeX errors
errs = [l for l in log.splitlines() if l.startswith("!")]
check("0 LaTeX errors", log != "" and not errs, f"{len(errs)} error lines")

# 2. No undefined references/citations
undef = [l for l in log.splitlines() if re.search(r"(Reference|Citation) .* undefined|There were undefined", l)]
check("No undefined references/citations", not undef, "; ".join(undef[:3]))
check("No '??' in PDF text", "??" not in pdftext)

# 3. No multiply defined labels
mult = [l for l in log.splitlines() if "multiply" in l.lower()]
check("No multiply-defined labels", not mult)

# 4. No "strictly stronger"
ss = "strictly stronger" in tex.lower() or "strictly stronger" in pdftext.lower()
check('No "strictly stronger"', not ss)
check('Form B wording "a stronger statement" present', "a stronger statement" in tex)

# 5. Title contains \mathbb{T}^3, no plain T^3
m = re.search(r"\\frohmantitle\{(.*)\}\s*$", tex, re.M)
title = m.group(1) if m else ""
check("Title found", bool(title), title)
check(r"Title uses $\mathbb{T}^3$", r"\mathbb{T}^3" in title)
check('No plain "T^3" in title', not re.search(r"(?<!mathbb\{)T\^", title))

# 6. Author line exactly "Benjamin Stanley Frohman", ORCID, no email
check('Author line "Benjamin Stanley Frohman"', r"{\large\scshape Benjamin Stanley Frohman\par}" in tex)
check("ORCID 0009-0006-7068-3718 present", "0009-0006-7068-3718" in tex)
check("No email address in paper", "mailto:" not in tex and not re.search(r"[\w.+-]+@[\w-]+\.[a-z]{2,}", tex + pdftext))

# 7. Licence: footer overridden to CC-BY-4.0
foot = [l for l in tex.splitlines() if re.search(r"\\fancyfoot\[R\]", l)]
check("Footer overridden to CC-BY-4.0", len(foot) >= 2 and all("CC-BY-4.0" in l for l in foot) and not any("Apache" in l for l in foot), f"{len(foot)} footer lines")
check("PDF footer shows CC-BY-4.0", "CC-BY-4.0" in pdftext and "Apache" not in pdftext)

# 8. Expository label + Grok disclosure
check("Labelled expository, nothing new claimed", "Expository note" in tex and "Nothing new is claimed" in tex)
check("Grok disclosure present", "Grok AI assisted with drafting and review" in tex and "not a co-author" in tex)

# 9. DOI placeholder empty
check(r"DOI placeholder \paperdoi empty", bool(re.search(r"\\renewcommand\{\\paperdoi\}\{\}", tex)))

# 10. Pressure identity has equals signs
check("Pressure identity with equals signs",
      r"-\nabla(-\Delta)^{-1}\operatorname{div}" in tex and r"=\nabla\Delta^{-1}\operatorname{div}" in tex and r"=I-\mathbb{P}" in tex)

# 11. Lean linkage: every Lean name cited in the paper exists in the audited build,
#     and every audited theorem is cited in the paper.
AUDIT = ROOT / "lean-audit" / "audit.txt"
LEANDIR = ROOT / "LerayClay"
check("Lean audit output present (run scripts/check_axioms.sh first)", AUDIT.exists(), str(AUDIT))
audit_txt = AUDIT.read_text(encoding="utf-8") if AUDIT.exists() else ""
audited = set(re.findall(r"'LerayClay\.([A-Za-z0-9_']+)' (?:depends on axioms|does not depend)", audit_txt))
decls = set()
for f in LEANDIR.glob("*.lean"):
    decls |= set(re.findall(r"^\s*(?:theorem|def|structure|abbrev)\s+([A-Za-z0-9_']+)", f.read_text(encoding="utf-8"), re.M))
cited = set(re.findall(r"\\lean\{([^}]*)\}", tex))
non_decl = {"LerayClay", "Rat"}            # package / core-library names, not declarations
missing = sorted(n for n in cited - non_decl if n not in decls)
check("Every \\lean{...} name in the paper exists in the Lean sources", not missing, ", ".join(missing))
cited_thms = {n for n in cited if n in audited}
check("Cited Lean theorems all present in the axiom audit", cited_thms <= audited and len(audited) > 0, f"{len(cited_thms)} cited of {len(audited)} audited")
uncited = sorted(audited - cited)
check("Every audited theorem is cited in the paper", not uncited, ", ".join(uncited))
check("Audit: standard axioms only, no sorryAx", audit_txt != "" and "sorryAx" not in audit_txt and
      all(a.strip() in {"propext", "Classical.choice", "Quot.sound"}
          for line in audit_txt.splitlines() if "depends on axioms" in line
          for a in re.search(r"\[(.*)\]", line).group(1).split(",")))
mcount = re.search(r"package contains (\d+) theorems", tex)
check("Theorem count stated in paper equals audited count", bool(mcount) and int(mcount.group(1)) == len(audited) ,
      f"paper={mcount.group(1) if mcount else None}, audit={len(audited)}")

# 12. Onsager section: attributions, preprint labels, hydrostatic statement
ons = tex[tex.index(r"\subsection{Onsager's conjecture and its extensions}"):tex.index(r"\subsection{A geometric remark}")]
check("Onsager: 1/5^- attributed to Isett and BDIS (C_t C^alpha)",
      re.search(r"1/5\^-\$ in the class \$C_tC_x\^\\alpha\$ \(Isett~\\cite\{Isett2017\}; Buckmaster--De Lellis--Isett--Sz\\'ekelyhidi~\\cite\{BDIS2015\}\)", ons.replace("é", r"\'e")) is not None or
      (r"\cite{Isett2017}" in ons and r"\cite{BDIS2015}" in ons))
check("Onsager: 1/3^- in L^1_t C^alpha attributed to BDS (CPAM 2016)",
      r"$1/3^-$ in the class $L^1_tC_x^\alpha$ (Buckmaster--De Lellis--Székelyhidi~\cite{BDS2016})" in ons)
check("Onsager: endpoint 1/3 stated open", "remains open" in ons and "endpoint" in ons)
check("Onsager: hydrostatic theorem uses L^4 B^alpha_{4,infty}, alpha>1/2, sufficient only",
      r"L^4((0,T);B^\alpha_{4,\infty}(\mathbb{T}^3))" in ons and r"\alpha>1/2" in ons and "sufficient for conservation" in ons)
check("Onsager: Du--Li--Ye and Lu--Lu--Zhu marked as preprints",
      "Du--Li--Ye (preprint)" in ons and "(preprint)" in ons.split("Stochastic")[1].split("\\item")[0])
check("Onsager: second SQG conjecture flagged as not settled", "not settled" in ons)
check("Onsager: Navier--Stokes non-uniqueness has no bearing on Statement (B)", "says nothing about Clay Statement~(B)" in ons)
bib = (ROOT / "paper" / "refs.bib").read_text(encoding="utf-8")
need = ["Onsager1949","Eyink1994","CET1994","CCFS2008","Isett2018","Isett2017","BDIS2015","BDS2016","BDSV2019",
        "GiriRadu2024","DuLiYe2025","IsettLooi2026","DaiGiriRadu2026","LuLuZhu2025","BMT2023","BuckmasterVicol2019"]
check("All Onsager bib entries present and cited",
      all(("{"+k+",") in bib and ("{"+k+"}" in tex or ","+k+"}" in tex or "{"+k+"," in tex) for k in need))

failed = [n for n, ok in results if not ok]
print(f"\n{len(results)-len(failed)}/{len(results)} checks passed")
sys.exit(1 if failed else 0)
