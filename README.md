# The Leray–Helmholtz Projection and the Clay Navier–Stokes Problem on 𝕋³: An Expository Companion Note

[![CI](https://github.com/BenFrohman/leray-clay-companion/actions/workflows/paper-ci.yml/badge.svg)](https://github.com/BenFrohman/leray-clay-companion/actions/workflows/paper-ci.yml)
[![Truth Gate](https://github.com/BenFrohman/leray-clay-companion/actions/workflows/truth-gate.yml/badge.svg)](https://github.com/BenFrohman/leray-clay-companion/actions/workflows/truth-gate.yml)
[![Kernel certificate](https://github.com/BenFrohman/leray-clay-companion/actions/workflows/kernel-certificate.yml/badge.svg)](https://github.com/BenFrohman/leray-clay-companion/actions/workflows/kernel-certificate.yml)
![Lean](https://img.shields.io/badge/Lean-v4.28.0-blue)
![Axioms](https://img.shields.io/badge/axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-informational)
![sorry](https://img.shields.io/badge/sorry-0-brightgreen)
[![Code: Apache-2.0](https://img.shields.io/badge/code-Apache--2.0-blue)](LICENSE)
[![Paper: CC BY 4.0](https://img.shields.io/badge/paper-CC%20BY%204.0-lightgrey)](LICENSE-CC-BY-4.0)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-a6ce39)](https://orcid.org/0009-0006-7068-3718)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25373404.svg)](https://doi.org/10.5281/zenodo.25373404)


**Author:** Benjamin Stanley Frohman — ORCID [0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718)
**Contact:** X.com [@Investor0x](https://x.com/Investor0x) / Bit21
Expository note collecting classical properties of the Leray–Helmholtz projection and verbatim Clay problem statements; all analytic results are classical and cited, and nothing new is claimed.
**Lean status:** Lean-checked symbol identities: **closed and proven unconditionally** (37 theorems, 0 `sorry`, standard axioms only); **analytic content: classical, cited** (not proved, not formalised).
**Licences:** code (Lean package, scripts, CI) is Apache-2.0 ([`LICENSE`](LICENSE)); the paper and its bibliography are CC-BY-4.0 ([`LICENSE-CC-BY-4.0`](LICENSE-CC-BY-4.0)). See [`NOTICE`](NOTICE).
**DOI:** [10.5281/zenodo.25373404](https://doi.org/10.5281/zenodo.25373404) (Zenodo version 1.0.1, 2026-12-18; concept [25005380](https://zenodo.org/records/25005380); previous version v1.0.0: [10.5281/zenodo.25005381](https://doi.org/10.5281/zenodo.25005381)).

## What this is

A short expository companion note that collects:

1. **The Leray–Helmholtz projection** — definition as the $L^2$-orthogonal projection onto the divergence-free fields, its Fourier multiplier on $\mathbb{T}^3$, and the projected Navier–Stokes equation with the pressure Poisson equation.
2. **Spectral properties of $\mathbb{P}$** — spectrum $\{0,1\}$ and eigenspaces, the Fourier realisation on $\mathbb{T}^3$, $\|\mathbb{P}\|=1$ on $H^s(\mathbb{T}^3)$, the pressure identity
   $-\nabla(-\Delta)^{-1}\operatorname{div}=\nabla\Delta^{-1}\operatorname{div}=I-\mathbb{P}$, equivalently $\mathbb{P}v=v+\nabla(-\Delta)^{-1}\operatorname{div}v$, and commutation with the Laplacian and the curl.
3. **What is Lean-checked** — the exact formal theorem statements (with their Lean names) for the finite Fourier-symbol identities behind items 1–2, and an explicit list of what is *not* Lean-checked.
4. **The Clay Navier–Stokes problem** — verbatim quotations (with the official numbering) of equations (1)–(3), conditions (4), (5), (8), (9), (10), (11), the four statements (A)–(D), and the official erratum, from C. L. Fefferman, *Existence and smoothness of the Navier–Stokes equation* (Clay Mathematics Institute, 2000), followed by points of alignment with the official text (including the Form B sentence on a-priori strain-integral bounds) and the prize rules, cited separately to the Clay rules page.
5. **Background remarks** — classical local existence (Kato; Fujita–Kato), small data, continuation criteria (Beale–Kato–Majda 1984, Ponce 1985, Kozono–Taniuchi 2000, Kozono–Ogawa–Taniuchi 2002); **Onsager's conjecture and its extensions** (Euler: Onsager, Eyink, Constantin–E–Titi, Cheskidov–Constantin–Friedlander–Shvydkoy, Isett, Buckmaster–De Lellis–Isett–Székelyhidi, Buckmaster–De Lellis–Székelyhidi, Buckmaster–De Lellis–Székelyhidi–Vicol; 2D Euler; SQG; stochastic Euler; hydrostatic Euler; with preprints marked as such); and a geometric remark on coadjoint orbits.

## What is Lean-checked (and what is not)

The Lean 4 package `LerayClay` (no dependencies; Lean core only; toolchain `leanprover/lean4:v4.28.0`) proves, over exact rationals, the finite-dimensional identities for the Fourier symbol of $\mathbb{P}$. For every mode $k\in\mathbb{Q}^3$ (in particular every $k\in\mathbb{Z}^3$), with $P_k=I-kk^{\mathsf T}/|k|^2$ for $k\ne0$ and $P_0=I$:

| Statement | Lean name (namespace `LerayClay`) |
|---|---|
| $P_0=I$; $I-P_0=0$ | `leray_symbol_zero_mode`, `pressure_symbol_zero_mode` |
| $P_k=I-kk^{\mathsf T}/\lvert k\rvert^2$ | `leray_symbol_formula` |
| $P_k^2=P_k$ (all $k\ne0$; all $k$; integer modes) | `leray_symbol_idem`, `leray_symbol_idem_all`, `leray_symbol_idem_int` |
| $P_k^{\mathsf T}=P_k$ | `leray_symbol_symm` |
| $P_kk=0$ | `leray_symbol_kills_gradient` |
| $k\cdot w=0\Rightarrow P_kw=w$; $k\cdot(P_kw)=0$ | `leray_symbol_fixes_divfree`, `leray_symbol_range_divfree` |
| $P_kw=0\iff w=\frac{k\cdot w}{\lvert k\rvert^2}k$ | `leray_symbol_ker` |
| eigenvalues of $P_k$ are exactly $0$ and $1$ | `leray_symbol_spectrum` (`…_eigenvalues`, `…_has_eigenvalue_zero`, `…_has_eigenvalue_one`) |
| pressure identity $kk^{\mathsf T}/\lvert k\rvert^2=I-P_k$ | `pressure_symbol_eq_one_sub_leray`, `leray_symbol_eq_one_add_neg_pressure` |
| complementary projections | `pressure_symbol_idem`, `leray_pressure_symbol_orthogonal` |
| $\lvert k\rvert^2P_k=\lvert k\rvert^2I-kk^{\mathsf T}$ | `leray_symbol_integral_scaling`, `leray_symbol_integral_scaling_int` |
| commutation with scalars / the symbol of $\Delta$ | `leray_symbol_commutes_scalar`, `leray_symbol_commutes_laplacian` |
| $[k]_\times P_k=[k]_\times=P_k[k]_\times$ ($\operatorname{curl}\mathbb{P}=\mathbb{P}\operatorname{curl}=\operatorname{curl}$ at the symbol level) | `cross_leray_symbol`, `leray_symbol_cross`, `cross_leray_symbol_vec` |
| $k\times k=0$; $k\cdot(k\times w)=0$; $[k]_\times w=k\times w$ | `cross_self_eq_zero`, `dot_cross_self_eq_zero`, `crossMat_mulVec` |

Hypotheses are named propositions passed as explicit arguments (`NonzeroMode`, `DivFreeMode`, `NonzeroIntMode`).

**Not Lean-checked** (classical results, cited): the operator statements on $L^2(\mathbb{T}^3)$ (orthogonal projection, $\sigma(\mathbb{P})=\{0,1\}$, eigenspaces; these need Fourier series and Plancherel), the $H^s$ bounds, everything about Navier–Stokes and the Clay problem, the continuation criteria, and Onsager's conjecture with all extensions. The Lean package does **not** prove, and this repository does not claim, any result about the Clay problem.

### Build counts (from the actual build)

Lean 4 `v4.28.0`, `lake build` succeeds. `scripts/check_axioms.sh`: **37 theorems** audited (= all `theorem` declarations in `LerayClay/Symbol.lean`), **0 `sorry`**, no custom axioms, no `native_decide`; every theorem depends only on `propext`, `Classical.choice`, `Quot.sound` (or a subset). The audit output is regenerated in `lean-audit/audit.txt` by the script and by CI.

```bash
lake build                      # builds the package
scripts/check_axioms.sh         # build + no-sorry/no-axiom scan + #print axioms audit
```

## Truth Gate (paper ↔ Lean)

Every theorem that Section 3 of the paper states as Lean-checked has its own lock entry in [`LerayClay/Semantics.lean`](LerayClay/Semantics.lean) (29 entries): an independent transcription of the paper's quoted statement (`paper_claim_<id>`, written in core vocabulary only), the statement of the Lean theorem (`formal_claim_<id>`), a proved equivalence between them (`intended_correspondence_<id>`) and a public theorem obtained only through it. The 29 transcriptions are **approved** under the author's standing rule of Nov 24, 2026 ("if the statments match and the matching statement typechecked/machine checked through the lean kernel as passing then i approve, merge it"): all 29 match and passed the official kernel run (see `TRUTH_GATE.md`). `scripts/verify-lock.sh` and the `truth-gate` workflow check this and the hashes in [`truth-gate.lock.json`](truth-gate.lock.json). See [`TRUTH_GATE.md`](TRUTH_GATE.md).

## Reproducibility

* **Pinned toolchain:** [`lean-toolchain`](lean-toolchain) = `leanprover/lean4:v4.28.0`; the package has no dependencies (Lean core only), so [`lake-manifest.json`](lake-manifest.json) lists no packages.
* **Official certificate:** the `kernel-certificate` workflow runs on every push and PR to `main` and uploads the artifact `kernel-certificate-<sha>-run<id>`: the full build log, the `#print axioms` output for every theorem (symbol theorems and Truth Gate public theorems), the sha256 of `lake-manifest.json` and `lean-toolchain` (the manifest must be the committed file, unchanged by the build), the sha256 of the paper source, and a `lean4checker` replay of every module.
* **Locally:**

```bash
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
lake build                      # the pinned toolchain is installed automatically
scripts/check_axioms.sh         # build + source scan + axiom audit of the 37 symbol theorems
scripts/verify-lock.sh          # Truth Gate: lock hashes, independence, completeness, axioms of the 29 public theorems
```

## AI assistance

Grok AI assisted with drafting and review of this note and of the Lean package; it is not a co-author. The author is responsible for the content.

## Build the paper

Engine: **XeLaTeX via Tectonic** (the shared template `paper/frohman-paper.sty` uses `fontspec`).

```bash
scripts/check_axioms.sh                  # writes lean-audit/audit.txt (needed by the paper check)
cd paper
tectonic -k leray-clay-companion.tex     # -k keeps .aux/.bbl/.log for the checks
cd ..
python3 scripts/check_paper.py           # source + log + PDF-text checks, incl. Lean-name linkage
```

`check_paper.py` verifies, among other things, that every `\lean{…}` name cited in the paper exists in the Lean sources, that every audited theorem is cited in the paper, and that the theorem count stated in the paper equals the audited count.

The template footer says Apache-2.0; the paper overrides it to CC-BY-4.0.

## Files

| Path | Purpose |
|---|---|
| `paper/leray-clay-companion.tex` | LaTeX source |
| `paper/frohman-paper.sty` | Shared typesetting template (unchanged copy) |
| `paper/refs.bib` | Bibliography (each entry checked against Crossref and/or arXiv) |
| `paper/leray-clay-companion.pdf` | Compiled PDF |
| `LerayClay/Basic.lean` | Vectors and $3\times3$ matrices over `Rat` |
| `LerayClay/Symbol.lean` | The theorems listed above |
| `LerayClay/Audit.lean` | `#print axioms` for every theorem |
| `LerayClay/Semantics.lean` | Truth Gate lock: paper transcriptions, formal claims, correspondences, public theorems |
| `LerayClay/AuditTruthGate.lean` | `#print axioms` for every Truth Gate public theorem |
| `truth-gate.lock.json`, `scripts/lock-entries.json`, `scripts/make-lock.py` | Lock hashes, quotes and the generator |
| `scripts/verify-lock.sh`, `TRUTH_GATE.md`, `ALIGNMENT_AUDIT.md` | Truth Gate checker, its rules, and the paper-to-Lean alignment audit |
| `scripts/check_axioms.sh`, `scripts/check_axiom_log.py` | Lean build + source scan + axiom audit |
| `scripts/check_paper.py` | Paper checks (incl. Lean-name linkage) |
| `.github/workflows/paper-ci.yml` | CI: Lean job (lean-action, leanchecker, audit) then paper job (Tectonic + checks) |
| `.github/workflows/truth-gate.yml` | Truth Gate on push and PR to `main` |
| `.github/workflows/kernel-certificate.yml` | Official kernel certificate artifact |
| `SECURITY.md`, `CITATION.cff`, `AUTHORS.md`, `.gitignore` | Policy, citation, authorship, ignore rules |
| `LICENSE`, `LICENSE-CC-BY-4.0`, `NOTICE` | Apache-2.0 (code), CC-BY-4.0 (paper), attribution notice |

## Citation

See [`CITATION.cff`](CITATION.cff).
