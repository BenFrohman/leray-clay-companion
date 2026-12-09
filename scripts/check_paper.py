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

# 9. Reserved Zenodo DOI
check(r"Reserved DOI \paperdoi{10.5281/zenodo.25005381}", r"\renewcommand{\paperdoi}{10.5281/zenodo.25005381}" in tex)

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

# 12. Onsager section: reconciled with Ben's final text + verified corrections
ons = tex[tex.index(r"\subsection{Onsager's conjecture and its extensions}"):tex.index(r"\subsection{A geometric remark}")]
check("Onsager: first sentence uses alpha<1/3 (not <=1/3) for non-conservation",
      r"non-conservation is possible for $\alpha<1/3$" in ons and r"\alpha\le 1/3" not in ons and r"\alpha\leq1/3" not in ons)
check("Onsager: 1/5^- attributed to Isett and BDIS (C_t C^alpha)",
      r"$1/5^-$ in $C_tC_x^\alpha$ (Isett~\cite{Isett2017}; Buckmaster--De Lellis--Isett--Székelyhidi~\cite{BDIS2015})" in ons)
check("Onsager: 1/3^- in L^1_t C^alpha attributed to BDS (CPAM 2016)",
      r"$1/3^-$ in $L^1_tC_x^\alpha$ (Buckmaster--De Lellis--Székelyhidi~\cite{BDS2016})" in ons)
check("Onsager: endpoint 1/3 stated open", "The endpoint $\\alpha=1/3$ itself remains open" in ons)
check("Onsager: hydrostatic theorem uses L^4_t B^alpha_{4,infty}, alpha>1/2, type I, sufficient only",
      r"L^4_tB^\alpha_{4,\infty}" in ons and r"\alpha>1/2" in ons and "sufficient condition" in ons and "type~I" in ons)
check("Onsager: hydrostatic flexible side open (final text sentence)",
      "no matching construction of non-conservative solutions near the threshold $1/2$ is known" in ons
      and "three of the four extensions are settled on the flexible side; the hydrostatic case remains open on the flexible side" in ons)
check("Onsager: Du--Li--Ye and Lu--Lu--Zhu marked as arXiv preprints",
      "arXiv preprint of Du--Li--Ye" in ons and r"arXiv preprint~\cite{LuLuZhu2025}" in ons)
check("Onsager: Dai--Giri--Radu theta in C^0_t C^{0-}_x, compact support in time, Nash + linear decoupling",
      r"$\theta\in C^0_tC^{0-}_x$ with compact support in time that violate Hamiltonian conservation" in ons
      and "Nash iteration combined with linear decoupling" in ons and "Newton--Nash" not in ons)
check("Onsager: second SQG Onsager-type conjecture (int F(theta) at 1/3) open",
      r"A second Onsager-type conjecture for SQG (conservation of $\textstyle\int F(\theta)$ at exponent $1/3$) remains open" in ons)
check("Onsager: stochastic strict pathwise inequality incl. martingale and noise-trace terms",
      "strict pathwise energy inequality (including the martingale and noise-trace terms)" in ons)
check("Onsager: closing -- none addresses smooth viscous NS; Buckmaster--Vicol says nothing about Clay (B)",
      "None of these results addresses the regularity of smooth solutions of the viscous Navier--Stokes equations" in ons
      and "this non-uniqueness says nothing about Clay Statement~(B)" in ons)
need = ["Onsager1949","Eyink1994","CET1994","CCFS2008","Isett2018","Isett2017","BDIS2015","BDS2016","BDSV2019",
        "GiriRadu2024","DuLiYe2025","IsettLooi2026","DaiGiriRadu2026","LuLuZhu2025","BMT2023","BuckmasterVicol2019"]
bib = (ROOT / "paper" / "refs.bib").read_text(encoding="utf-8")
check("All Onsager bib entries present and cited",
      all(("{"+k+",") in bib and ("{"+k+"}" in tex or ","+k+"}" in tex or "{"+k+"," in tex) for k in need))

failed = [n for n, ok in results if not ok]
print(f"\n{len(results)-len(failed)}/{len(results)} checks passed")
sys.exit(1 if failed else 0)
