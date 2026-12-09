# Paper-to-Lean alignment audit

Author: Benjamin Stanley Frohman. Scope: every theorem that Section 3 ("What is Lean-checked", subsection "The formal theorem statements") of `paper/leray-clay-companion.tex` states as Lean-checked.

* Paper: `paper/leray-clay-companion.tex`, sha256 `f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576`.
* Method: for each statement, `LerayClay/Semantics.lean` holds an independent transcription of the paper's quoted words (`paper_claim_<id>`, core vocabulary only), the exact type of the built Lean theorem (`formal_claim_<id>`), and a kernel-checked equivalence between them. `scripts/verify-lock.sh` additionally fails if a theorem listed in Section 3 has no entry, if a quote is not verbatim in the paper, or if any hash differs.
* Result: **29 of 29 statements match their built theorems exactly; 0 mismatches; no statement was weakened or edited.** Every `\lean{}` name in the paper exists in the build (`scripts/check_paper.py`), and the 8 auxiliary lemmas named but not stated in the paper (`normSq_eq_zero_iff`, `normSq_ne_zero`, `invNormSq_spec`, `nonzeroMode_of_int`, `mulVec_smul`, `mulVec_mul`, `sq_nonneg'`, `mul_self_eq_zero'`) are name-checked and axiom-audited.
* Hypotheses: each conditional statement keeps its hypothesis explicit on both sides (`k ≠ 0`, `k · w = 0`, `(a,b,c) ≠ (0,0,0)`).
* Status: the `paper_claim` transcriptions are approved under the author's standing rule of Nov 24, 2026 ("if the statments match and the matching statement typechecked/machine checked through the lean kernel as passing then i approve, merge it"); see `TRUTH_GATE.md`.

| # | Lock id | Lean theorem | Public theorem | Quote from the paper |
|---|---|---|---|---|
| 1 | `formula` | `LerayClay.leray_symbol_formula` | `LerayClay.Semantics.leray_symbol_formula_locked` | `\lean{leray_symbol_formula}: $P_k=I-\Pi_k$.` |
| 2 | `idem` | `LerayClay.leray_symbol_idem` | `LerayClay.Semantics.leray_symbol_idem_locked` | `\lean{leray_symbol_idem}: $P_k^2=P_k$.` |
| 3 | `idem_all` | `LerayClay.leray_symbol_idem_all` | `LerayClay.Semantics.leray_symbol_idem_all_locked` | `\lean{leray_symbol_idem_all}: the same for \emph{every} $k$, including $k=0$.` |
| 4 | `symm` | `LerayClay.leray_symbol_symm` | `LerayClay.Semantics.leray_symbol_symm_locked` | `\lean{leray_symbol_symm}: $P_k^{\mathsf T}=P_k$.` |
| 5 | `press_eq` | `LerayClay.pressure_symbol_eq_one_sub_leray` | `LerayClay.Semantics.pressure_symbol_eq_one_sub_leray_locked` | `\lean{pressure_symbol_eq_one_sub_leray}: $\Pi_k=I-P_k$` |
| 6 | `one_add_neg` | `LerayClay.leray_symbol_eq_one_add_neg_pressure` | `LerayClay.Semantics.leray_symbol_eq_one_add_neg_pressure_locked` | `\lean{leray_symbol_eq_one_add_neg_pressure}: $P_k=I+(-1)\,\Pi_k$` |
| 7 | `press_idem` | `LerayClay.pressure_symbol_idem` | `LerayClay.Semantics.pressure_symbol_idem_locked` | `\lean{pressure_symbol_idem}: $\Pi_k^2=\Pi_k$.` |
| 8 | `orth` | `LerayClay.leray_pressure_symbol_orthogonal` | `LerayClay.Semantics.leray_pressure_symbol_orthogonal_locked` | `\lean{leray_pressure_symbol_orthogonal}: $P_k\Pi_k=0$.` |
| 9 | `scaling` | `LerayClay.leray_symbol_integral_scaling` | `LerayClay.Semantics.leray_symbol_integral_scaling_locked` | `\lean{leray_symbol_integral_scaling}: $\|k\|^2P_k=\|k\|^2I-kk^{\mathsf T}$ (integral entries when $k\in\mathbb{Z}^3$).` |
| 10 | `cross_left` | `LerayClay.cross_leray_symbol` | `LerayClay.Semantics.cross_leray_symbol_locked` | `\lean{cross_leray_symbol}: $[k]_\times P_k=[k]_\times$.` |
| 11 | `cross_right` | `LerayClay.leray_symbol_cross` | `LerayClay.Semantics.leray_symbol_cross_locked` | `\lean{leray_symbol_cross}: $P_k[k]_\times=[k]_\times$.` |
| 12 | `commutes_laplacian` | `LerayClay.leray_symbol_commutes_laplacian` | `LerayClay.Semantics.leray_symbol_commutes_laplacian_locked` | `\lean{leray_symbol_commutes_laplacian}: in particular with the symbol $-\|k\|^2I$ of $\Delta$, for every $k$.` |
| 13 | `zero_mode` | `LerayClay.leray_symbol_zero_mode` | `LerayClay.Semantics.leray_symbol_zero_mode_locked` | `\lean{leray_symbol_zero_mode}: $P_0=I$.` |
| 14 | `pressure_zero` | `LerayClay.pressure_symbol_zero_mode` | `LerayClay.Semantics.pressure_symbol_zero_mode_locked` | `\lean{pressure_symbol_zero_mode}: $I-P_0=0$.` |
| 15 | `idem_int` | `LerayClay.leray_symbol_idem_int` | `LerayClay.Semantics.leray_symbol_idem_int_locked` | `\lean{leray_symbol_idem_int}: the same for every integer mode $k\in\mathbb{Z}^3\setminus\{0\}$.` |
| 16 | `scaling_int` | `LerayClay.leray_symbol_integral_scaling_int` | `LerayClay.Semantics.leray_symbol_integral_scaling_int_locked` | `\lean{leray_symbol_integral_scaling_int}: the integer-mode form.` |
| 17 | `kills` | `LerayClay.leray_symbol_kills_gradient` | `LerayClay.Semantics.leray_symbol_kills_gradient_locked` | `\lean{leray_symbol_kills_gradient}: $P_kk=0$.` |
| 18 | `fixes` | `LerayClay.leray_symbol_fixes_divfree` | `LerayClay.Semantics.leray_symbol_fixes_divfree_locked` | `\lean{leray_symbol_fixes_divfree}: if $k\cdot w=0$ then $P_kw=w$.` |
| 19 | `range` | `LerayClay.leray_symbol_range_divfree` | `LerayClay.Semantics.leray_symbol_range_divfree_locked` | `\lean{leray_symbol_range_divfree}: $k\cdot(P_kw)=0$ for every $w$.` |
| 20 | `ker` | `LerayClay.leray_symbol_ker` | `LerayClay.Semantics.leray_symbol_ker_locked` | `\lean{leray_symbol_ker}: $P_kw=0$ if and only if $w=\dfrac{k\cdot w}{\|k\|^2}\,k$.` |
| 21 | `eigenvalues` | `LerayClay.leray_symbol_eigenvalues` | `LerayClay.Semantics.leray_symbol_eigenvalues_locked` | `every eigenvalue of $P_k$ in $\mathbb{Q}$ is $0$ or $1$` |
| 22 | `eig_zero` | `LerayClay.leray_symbol_has_eigenvalue_zero` | `LerayClay.Semantics.leray_symbol_has_eigenvalue_zero_locked` | `both $0$ and $1$ occur` |
| 23 | `eig_one` | `LerayClay.leray_symbol_has_eigenvalue_one` | `LerayClay.Semantics.leray_symbol_has_eigenvalue_one_locked` | `both $0$ and $1$ occur` |
| 24 | `spectrum` | `LerayClay.leray_symbol_spectrum` | `LerayClay.Semantics.leray_symbol_spectrum_locked` | `\lean{leray_symbol_spectrum}: every eigenvalue of $P_k$ in $\mathbb{Q}$ is $0$ or $1$, and both $0$ and $1$ occur` |
| 25 | `commutes_scalar` | `LerayClay.leray_symbol_commutes_scalar` | `LerayClay.Semantics.leray_symbol_commutes_scalar_locked` | `\lean{leray_symbol_commutes_scalar}: $P_k$ commutes with every scalar multiple $cI$ of the identity.` |
| 26 | `cross_vec` | `LerayClay.cross_leray_symbol_vec` | `LerayClay.Semantics.cross_leray_symbol_vec_locked` | `\lean{cross_leray_symbol_vec}: $k\times(P_kw)=k\times w$ and $P_k(k\times w)=k\times w$.` |
| 27 | `cross_self` | `LerayClay.cross_self_eq_zero` | `LerayClay.Semantics.cross_self_eq_zero_locked` | `\lean{cross_self_eq_zero}: $k\times k=0$ ($\operatorname{curl}\nabla=0$).` |
| 28 | `dot_cross` | `LerayClay.dot_cross_self_eq_zero` | `LerayClay.Semantics.dot_cross_self_eq_zero_locked` | `\lean{dot_cross_self_eq_zero}: $k\cdot(k\times w)=0$ ($\operatorname{div}\operatorname{curl}=0$).` |
| 29 | `crossmat` | `LerayClay.crossMat_mulVec` | `LerayClay.Semantics.crossMat_mulVec_locked` | `\lean{crossMat_mulVec}: $[k]_\times w=k\times w$.` |
