/-
Author: Benjamin Stanley Frohman
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Benjamin Stanley Frohman.
(AI assistance: Grok AI assisted with drafting and review; it is not a co-author.)

`LerayClay.Semantics`: the Truth Gate lock for the companion note (see `TRUTH_GATE.md`).

For every theorem that Section 3 of `paper/leray-clay-companion.tex` states as Lean-checked there is
one lock entry `<id>` consisting of

* `paper_claim_<id>`: an independent transcription of the paper's quoted statement, written only in
  core Lean vocabulary (`Rat`, `Prod`) declared inside the `PAPER TRANSCRIPTION` region below. It never
  mentions the development's own constants, and it is never an alias of `formal_claim_<id>`;
* `formal_claim_<id>`: the statement of the corresponding theorem of `LerayClay.Symbol`;
* `intended_correspondence_<id> : formal_claim_<id> ↔ paper_claim_<id>`, proved by real reasoning
  (a transport across the bridge `toVec`/`toMat`, never `Iff.rfl`);
* the public theorem `<name>_locked : paper_claim_<id>`, obtained only as `intended_correspondence_<id>.mp`.

`scripts/verify-lock.sh` checks all of this and pins it by sha256 in `truth-gate.lock.json`.
Never edit this file or the lock to make the gate pass: a mismatch stays red and is reported.
-/
import LerayClay.Symbol

namespace LerayClay.Semantics


-- BEGIN PAPER TRANSCRIPTION
/-! ### Vocabulary of the paper (Section 3, "Setting and notation"), in core Lean only -/

/-- A vector `(k₁, k₂, k₃)` of `ℚ³`. -/
abbrev Vec : Type := Rat × Rat × Rat
/-- A `3 × 3` matrix over `ℚ`, given by its three rows. -/
abbrev Mat : Type := Vec × Vec × Vec

def vzero : Vec := (0, 0, 0)
def vadd (u v : Vec) : Vec := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
def vsub (u v : Vec) : Vec := (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)
def vsmul (c : Rat) (u : Vec) : Vec := (c * u.1, c * u.2.1, c * u.2.2)
/-- The dot product `u · v`. -/
def vdot (u v : Vec) : Rat := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2
/-- `|u|² = u · u`. -/
def vnormSq (u : Vec) : Rat := vdot u u
/-- The cross product `u × v`. -/
def vcross (u v : Vec) : Vec :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2, u.1 * v.2.1 - u.2.1 * v.1)
/-- The matrix `u vᵀ`. -/
def vouter (u v : Vec) : Mat :=
  ((u.1 * v.1, u.1 * v.2.1, u.1 * v.2.2),
   (u.2.1 * v.1, u.2.1 * v.2.1, u.2.1 * v.2.2),
   (u.2.2 * v.1, u.2.2 * v.2.1, u.2.2 * v.2.2))

/-- The identity matrix `I`. -/
def Imat : Mat := ((1, 0, 0), (0, 1, 0), (0, 0, 1))
/-- The zero matrix. -/
def Zmat : Mat := (vzero, vzero, vzero)
def madd (A B : Mat) : Mat := (vadd A.1 B.1, vadd A.2.1 B.2.1, vadd A.2.2 B.2.2)
def msub (A B : Mat) : Mat := (vsub A.1 B.1, vsub A.2.1 B.2.1, vsub A.2.2 B.2.2)
def msmul (c : Rat) (A : Mat) : Mat := (vsmul c A.1, vsmul c A.2.1, vsmul c A.2.2)
/-- The transpose `Aᵀ`. -/
def mtrans (A : Mat) : Mat :=
  ((A.1.1, A.2.1.1, A.2.2.1), (A.1.2.1, A.2.1.2.1, A.2.2.2.1), (A.1.2.2, A.2.1.2.2, A.2.2.2.2))
/-- The matrix–vector product `A v` (row · vector). -/
def mvec (A : Mat) (v : Vec) : Vec := (vdot A.1 v, vdot A.2.1 v, vdot A.2.2 v)
/-- The matrix product `A B` (row of `A` · column of `B`). -/
def mm (A B : Mat) : Mat :=
  ((vdot A.1 (mtrans B).1, vdot A.1 (mtrans B).2.1, vdot A.1 (mtrans B).2.2),
   (vdot A.2.1 (mtrans B).1, vdot A.2.1 (mtrans B).2.1, vdot A.2.1 (mtrans B).2.2),
   (vdot A.2.2 (mtrans B).1, vdot A.2.2 (mtrans B).2.1, vdot A.2.2 (mtrans B).2.2))
/-- The matrix `[k]ₓ` of `w ↦ k × w`. -/
def crossm (k : Vec) : Mat :=
  ((0, -k.2.2, k.2.1), (k.2.2, 0, -k.1), (-k.2.1, k.1, 0))

/-- `Π_k = k kᵀ / |k|²`, the symbol of `∇ Δ⁻¹ div` (for `k ≠ 0`). -/
def PiK (k : Vec) : Mat := msmul (1 / vnormSq k) (vouter k k)
/-- `P_k = I - k kᵀ / |k|²` for `k ≠ 0`, and `P₀ = I`. -/
def Pk (k : Vec) : Mat := if k = vzero then Imat else msub Imat (PiK k)
/-- `c ∈ ℚ` is an eigenvalue of `A`: some nonzero vector `w` has `A w = c w`. -/
def IsEig (A : Mat) (c : Rat) : Prop := ∃ w : Vec, w ≠ vzero ∧ mvec A w = vsmul c w

/-- Paper statement for `leray_symbol_formula`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "Unless stated otherwise $k\neq0$ (hypothesis \lean{NonzeroMode})."
@quote: "\lean{leray_symbol_formula}: $P_k=I-\Pi_k$."
-/
def paper_claim_formula : Prop :=
  ∀ k : Vec, k ≠ vzero →
    Pk k = msub Imat (PiK k)

/-- Paper statement for `leray_symbol_idem`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "Unless stated otherwise $k\neq0$ (hypothesis \lean{NonzeroMode})."
@quote: "\lean{leray_symbol_idem}: $P_k^2=P_k$."
-/
def paper_claim_idem : Prop :=
  ∀ k : Vec, k ≠ vzero →
    mm (Pk k) (Pk k) = Pk k

/-- Paper statement for `leray_symbol_idem_all`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "\lean{leray_symbol_idem_all}: the same for \emph{every} $k$, including $k=0$."
-/
def paper_claim_idem_all : Prop :=
  ∀ k : Vec,
    mm (Pk k) (Pk k) = Pk k

/-- Paper statement for `leray_symbol_symm`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "Unless stated otherwise $k\neq0$ (hypothesis \lean{NonzeroMode})."
@quote: "\lean{leray_symbol_symm}: $P_k^{\mathsf T}=P_k$."
-/
def paper_claim_symm : Prop :=
  ∀ k : Vec, k ≠ vzero →
    mtrans (Pk k) = Pk k

/-- Paper statement for `pressure_symbol_eq_one_sub_leray`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "Unless stated otherwise $k\neq0$ (hypothesis \lean{NonzeroMode})."
@quote: "\lean{pressure_symbol_eq_one_sub_leray}: $\Pi_k=I-P_k$"
-/
def paper_claim_press_eq : Prop :=
  ∀ k : Vec, k ≠ vzero →
    PiK k = msub Imat (Pk k)

/-- Paper statement for `leray_symbol_eq_one_add_neg_pressure`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "Unless stated otherwise $k\neq0$ (hypothesis \lean{NonzeroMode})."
@quote: "\lean{leray_symbol_eq_one_add_neg_pressure}: $P_k=I+(-1)\,\Pi_k$"
-/
def paper_claim_one_add_neg : Prop :=
  ∀ k : Vec, k ≠ vzero →
    Pk k = madd Imat (msmul (-1) (PiK k))

/-- Paper statement for `pressure_symbol_idem`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "Unless stated otherwise $k\neq0$ (hypothesis \lean{NonzeroMode})."
@quote: "\lean{pressure_symbol_idem}: $\Pi_k^2=\Pi_k$."
-/
def paper_claim_press_idem : Prop :=
  ∀ k : Vec, k ≠ vzero →
    mm (PiK k) (PiK k) = PiK k

/-- Paper statement for `leray_pressure_symbol_orthogonal`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "Unless stated otherwise $k\neq0$ (hypothesis \lean{NonzeroMode})."
@quote: "\lean{leray_pressure_symbol_orthogonal}: $P_k\Pi_k=0$."
-/
def paper_claim_orth : Prop :=
  ∀ k : Vec, k ≠ vzero →
    mm (Pk k) (PiK k) = Zmat

/-- Paper statement for `leray_symbol_integral_scaling`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "Unless stated otherwise $k\neq0$ (hypothesis \lean{NonzeroMode})."
@quote: "\lean{leray_symbol_integral_scaling}: $|k|^2P_k=|k|^2I-kk^{\mathsf T}$ (integral entries when $k\in\mathbb{Z}^3$)."
-/
def paper_claim_scaling : Prop :=
  ∀ k : Vec, k ≠ vzero →
    msmul (vnormSq k) (Pk k) = msub (msmul (vnormSq k) Imat) (vouter k k)

/-- Paper statement for `cross_leray_symbol`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "Unless stated otherwise $k\neq0$ (hypothesis \lean{NonzeroMode})."
@quote: "\lean{cross_leray_symbol}: $[k]_\times P_k=[k]_\times$."
-/
def paper_claim_cross_left : Prop :=
  ∀ k : Vec, k ≠ vzero →
    mm (crossm k) (Pk k) = crossm k

/-- Paper statement for `leray_symbol_cross`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "Unless stated otherwise $k\neq0$ (hypothesis \lean{NonzeroMode})."
@quote: "\lean{leray_symbol_cross}: $P_k[k]_\times=[k]_\times$."
-/
def paper_claim_cross_right : Prop :=
  ∀ k : Vec, k ≠ vzero →
    mm (Pk k) (crossm k) = crossm k

/-- Paper statement for `leray_symbol_commutes_laplacian`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "\lean{leray_symbol_commutes_laplacian}: in particular with the symbol $-|k|^2I$ of $\Delta$, for every $k$."
-/
def paper_claim_commutes_laplacian : Prop :=
  ∀ k : Vec,
    mm (msmul (-(vnormSq k)) Imat) (Pk k) = mm (Pk k) (msmul (-(vnormSq k)) Imat)

/-- Paper statement for `leray_symbol_zero_mode`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "\lean{leray_symbol_zero_mode}: $P_0=I$."
-/
def paper_claim_zero_mode : Prop :=
  Pk vzero = Imat

/-- Paper statement for `pressure_symbol_zero_mode`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "\lean{pressure_symbol_zero_mode}: $I-P_0=0$."
-/
def paper_claim_pressure_zero : Prop :=
  msub Imat (Pk vzero) = Zmat

/-- Paper statement for `leray_symbol_idem_int`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "\lean{leray_symbol_idem_int}: the same for every integer mode $k\in\mathbb{Z}^3\setminus\{0\}$."
-/
def paper_claim_idem_int : Prop :=
  ∀ a b c : Int, ¬ (a = 0 ∧ b = 0 ∧ c = 0) →
    mm (Pk ((a : Rat), (b : Rat), (c : Rat))) (Pk ((a : Rat), (b : Rat), (c : Rat))) =
      Pk ((a : Rat), (b : Rat), (c : Rat))

/-- Paper statement for `leray_symbol_integral_scaling_int`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "\lean{leray_symbol_integral_scaling_int}: the integer-mode form."
-/
def paper_claim_scaling_int : Prop :=
  ∀ a b c : Int, ¬ (a = 0 ∧ b = 0 ∧ c = 0) →
    msmul (vnormSq ((a : Rat), (b : Rat), (c : Rat))) (Pk ((a : Rat), (b : Rat), (c : Rat))) =
      msub (msmul (vnormSq ((a : Rat), (b : Rat), (c : Rat))) Imat)
        (vouter ((a : Rat), (b : Rat), (c : Rat)) ((a : Rat), (b : Rat), (c : Rat)))

/-- Paper statement for `leray_symbol_kills_gradient`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "Unless stated otherwise $k\neq0$ (hypothesis \lean{NonzeroMode})."
@quote: "\lean{leray_symbol_kills_gradient}: $P_kk=0$."
-/
def paper_claim_kills : Prop :=
  ∀ k : Vec, k ≠ vzero →
    mvec (Pk k) k = vzero

/-- Paper statement for `leray_symbol_fixes_divfree`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "Unless stated otherwise $k\neq0$ (hypothesis \lean{NonzeroMode})."
@quote: "\lean{leray_symbol_fixes_divfree}: if $k\cdot w=0$ then $P_kw=w$."
-/
def paper_claim_fixes : Prop :=
  ∀ k w : Vec, k ≠ vzero → vdot k w = 0 →
    mvec (Pk k) w = w

/-- Paper statement for `leray_symbol_range_divfree`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "Unless stated otherwise $k\neq0$ (hypothesis \lean{NonzeroMode})."
@quote: "\lean{leray_symbol_range_divfree}: $k\cdot(P_kw)=0$ for every $w$."
-/
def paper_claim_range : Prop :=
  ∀ k w : Vec, k ≠ vzero →
    vdot k (mvec (Pk k) w) = 0

/-- Paper statement for `leray_symbol_ker`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "Unless stated otherwise $k\neq0$ (hypothesis \lean{NonzeroMode})."
@quote: "\lean{leray_symbol_ker}: $P_kw=0$ if and only if $w=\dfrac{k\cdot w}{|k|^2}\,k$."
-/
def paper_claim_ker : Prop :=
  ∀ k w : Vec, k ≠ vzero →
    (mvec (Pk k) w = vzero ↔ w = vsmul (vdot k w / vnormSq k) k)

/-- Paper statement for `leray_symbol_eigenvalues`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "Unless stated otherwise $k\neq0$ (hypothesis \lean{NonzeroMode})."
@quote: "every eigenvalue of $P_k$ in $\mathbb{Q}$ is $0$ or $1$"
-/
def paper_claim_eigenvalues : Prop :=
  ∀ k : Vec, k ≠ vzero → ∀ c : Rat, IsEig (Pk k) c → c = 0 ∨ c = 1

/-- Paper statement for `leray_symbol_has_eigenvalue_zero`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "Unless stated otherwise $k\neq0$ (hypothesis \lean{NonzeroMode})."
@quote: "both $0$ and $1$ occur"
-/
def paper_claim_eig_zero : Prop :=
  ∀ k : Vec, k ≠ vzero → IsEig (Pk k) 0

/-- Paper statement for `leray_symbol_has_eigenvalue_one`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "Unless stated otherwise $k\neq0$ (hypothesis \lean{NonzeroMode})."
@quote: "both $0$ and $1$ occur"
-/
def paper_claim_eig_one : Prop :=
  ∀ k : Vec, k ≠ vzero → IsEig (Pk k) 1

/-- Paper statement for `leray_symbol_spectrum`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "Unless stated otherwise $k\neq0$ (hypothesis \lean{NonzeroMode})."
@quote: "\lean{leray_symbol_spectrum}: every eigenvalue of $P_k$ in $\mathbb{Q}$ is $0$ or $1$, and both $0$ and $1$ occur"
-/
def paper_claim_spectrum : Prop :=
  ∀ k : Vec, k ≠ vzero →
    (∀ c : Rat, IsEig (Pk k) c → c = 0 ∨ c = 1) ∧ IsEig (Pk k) 0 ∧ IsEig (Pk k) 1

/-- Paper statement for `leray_symbol_commutes_scalar`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "\lean{leray_symbol_commutes_scalar}: $P_k$ commutes with every scalar multiple $cI$ of the identity."
-/
def paper_claim_commutes_scalar : Prop :=
  ∀ (k : Vec) (c : Rat), mm (msmul c Imat) (Pk k) = mm (Pk k) (msmul c Imat)

/-- Paper statement for `cross_leray_symbol_vec`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "Unless stated otherwise $k\neq0$ (hypothesis \lean{NonzeroMode})."
@quote: "\lean{cross_leray_symbol_vec}: $k\times(P_kw)=k\times w$ and $P_k(k\times w)=k\times w$."
-/
def paper_claim_cross_vec : Prop :=
  ∀ k w : Vec, k ≠ vzero →
    vcross k (mvec (Pk k) w) = vcross k w ∧ mvec (Pk k) (vcross k w) = vcross k w

/-- Paper statement for `cross_self_eq_zero`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "\lean{cross_self_eq_zero}: $k\times k=0$ ($\operatorname{curl}\nabla=0$)."
-/
def paper_claim_cross_self : Prop :=
  ∀ k : Vec, vcross k k = vzero

/-- Paper statement for `dot_cross_self_eq_zero`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "\lean{dot_cross_self_eq_zero}: $k\cdot(k\times w)=0$ ($\operatorname{div}\operatorname{curl}=0$)."
-/
def paper_claim_dot_cross : Prop :=
  ∀ k w : Vec, vdot k (vcross k w) = 0

/-- Paper statement for `crossMat_mulVec`.
@paper: paper/leray-clay-companion.tex
@sha256: f792fd95b25ca01a1a3412b18722b567f990cfea75218c8607b556bcb2077576
@section: Section 3 (What is Lean-checked), The formal theorem statements
@quote: "\lean{crossMat_mulVec}: $[k]_\times w=k\times w$."
-/
def paper_claim_crossmat : Prop :=
  ∀ k w : Vec, mvec (crossm k) w = vcross k w

-- END PAPER TRANSCRIPTION

/-! ### The bridge between the development's vectors/matrices and the paper's -/

def toVec (v : V3) : Vec := (v.x, v.y, v.z)
def ofVec (u : Vec) : V3 := ⟨u.1, u.2.1, u.2.2⟩
def toMat (A : M3) : Mat := (toVec A.r1, toVec A.r2, toVec A.r3)

theorem toVec_ofVec (u : Vec) : toVec (ofVec u) = u := rfl
theorem ofVec_toVec (v : V3) : ofVec (toVec v) = v := rfl

theorem toVec_inj {a b : V3} (h : toVec a = toVec b) : a = b :=
  (ofVec_toVec a).symm.trans ((congrArg ofVec h).trans (ofVec_toVec b))

theorem toMat_inj {A B : M3} (h : toMat A = toMat B) : A = B := by
  obtain ⟨a1, a2, a3⟩ := A
  obtain ⟨b1, b2, b3⟩ := B
  have h1 : toVec a1 = toVec b1 := congrArg Prod.fst h
  have h2 : toVec a2 = toVec b2 := congrArg (fun p => p.2.1) h
  have h3 : toVec a3 = toVec b3 := congrArg (fun p => p.2.2) h
  have e1 := toVec_inj h1
  have e2 := toVec_inj h2
  have e3 := toVec_inj h3
  subst e1
  subst e2
  subst e3
  rfl

theorem toVec_zero : toVec V3.zero = vzero := rfl
theorem toVec_smul (c : Rat) (a : V3) : toVec (V3.smul c a) = vsmul c (toVec a) := rfl
theorem toVec_cross (a b : V3) : toVec (V3.cross a b) = vcross (toVec a) (toVec b) := rfl
theorem toVec_mulVec (A : M3) (w : V3) : toVec (M3.mulVec A w) = mvec (toMat A) (toVec w) := rfl
theorem toVec_ofInts (a b c : Int) :
    toVec (V3.ofInts a b c) = ((a : Rat), (b : Rat), (c : Rat)) := rfl
theorem dot_hom (a b : V3) : V3.dot a b = vdot (toVec a) (toVec b) := rfl
theorem normSq_hom (a : V3) : V3.normSq a = vnormSq (toVec a) := rfl
theorem invNormSq_hom (a : V3) : invNormSq a = (vnormSq (toVec a))⁻¹ := rfl

theorem toMat_id : toMat M3.id = Imat := rfl
theorem toMat_zero : toMat M3.zero = Zmat := rfl
theorem toMat_add (A B : M3) : toMat (M3.add A B) = madd (toMat A) (toMat B) := rfl
theorem toMat_sub (A B : M3) : toMat (M3.sub A B) = msub (toMat A) (toMat B) := rfl
theorem toMat_smul (c : Rat) (A : M3) : toMat (M3.smul c A) = msmul c (toMat A) := rfl
theorem toMat_transpose (A : M3) : toMat (M3.transpose A) = mtrans (toMat A) := rfl
theorem toMat_mul (A B : M3) : toMat (M3.mul A B) = mm (toMat A) (toMat B) := rfl
theorem toMat_outer (a b : V3) : toMat (M3.outer a b) = vouter (toVec a) (toVec b) := rfl
theorem toMat_crossMat (k : V3) : toMat (M3.crossMat k) = crossm (toVec k) := rfl

theorem toMat_pressure (k : V3) : toMat (pressureSymbol k) = PiK (toVec k) := by
  have h : invNormSq k = 1 / vnormSq (toVec k) := by
    show (V3.normSq k)⁻¹ = 1 / V3.normSq k
    rw [Rat.div_def, Rat.one_mul]
  exact congrArg (fun c => msmul c (vouter (toVec k) (toVec k))) h

theorem toMat_leray (k : V3) : toMat (lerayMultiplier k) = Pk (toVec k) := by
  by_cases h : k = V3.zero
  · subst h
    have e1 : V3.zero = V3.zero := rfl
    have e2 : toVec V3.zero = vzero := rfl
    unfold lerayMultiplier Pk
    rw [if_pos e1, if_pos e2]
    try exact toMat_id
  · have h' : toVec k ≠ vzero := fun e => h (toVec_inj (b := V3.zero) e)
    unfold lerayMultiplier Pk
    rw [if_neg h, if_neg h', toMat_sub, toMat_id, toMat_pressure]

theorem nz_ofVec {k : Vec} (hk : k ≠ vzero) : NonzeroMode (ofVec k) := by
  show ofVec k ≠ V3.zero
  intro e
  apply hk
  have := congrArg toVec e
  rw [toVec_ofVec] at this
  exact this

theorem nz_toVec {k : V3} (hk : NonzeroMode k) : toVec k ≠ vzero := by
  intro e
  exact hk (toVec_inj (b := V3.zero) e)

theorem isEig_iff (A : M3) (c : Rat) : IsEigenvalue A c ↔ IsEig (toMat A) c := by
  constructor
  · rintro ⟨w, hw, e⟩
    refine ⟨toVec w, fun h => hw (toVec_inj (b := V3.zero) h), ?_⟩
    have := congrArg toVec e
    rw [toVec_mulVec, toVec_smul] at this
    exact this
  · rintro ⟨w, hw, e⟩
    refine ⟨ofVec w, ?_, ?_⟩
    · intro h
      apply hw
      have := congrArg toVec h
      rw [toVec_ofVec] at this
      exact this
    · apply toVec_inj
      rw [toVec_mulVec, toVec_smul, toVec_ofVec]
      exact e

theorem isEig_leray_iff (k : V3) (c : Rat) :
    IsEigenvalue (lerayMultiplier k) c ↔ IsEig (Pk (toVec k)) c := by
  rw [isEig_iff, toMat_leray]

theorem isEig_leray_vec (k : Vec) (c : Rat) :
    IsEigenvalue (lerayMultiplier (ofVec k)) c ↔ IsEig (Pk k) c := by
  rw [isEig_leray_iff, toVec_ofVec]

/-- Rewrites a statement across the bridge and closes it with the given term. -/
local macro "hom_using " t:term : tactic =>
  `(tactic| simpa only [toMat_leray, toMat_pressure, toMat_mul, toMat_sub, toMat_add, toMat_smul, toMat_transpose, toMat_id,
    toMat_zero, toMat_outer, toMat_crossMat, toVec_mulVec, toVec_smul, toVec_cross, toVec_zero,
    toVec_ofVec, toVec_ofInts, dot_hom, normSq_hom, invNormSq_hom, Rat.div_def] using $t)

/-! ### The lock entries -/

/-- The statement of `LerayClay.leray_symbol_formula`, in the development's own definitions. -/
def formal_claim_formula : Prop :=
  ∀ k : V3, NonzeroMode k →
    lerayMultiplier k = M3.sub M3.id (pressureSymbol k)

theorem intended_correspondence_formula : formal_claim_formula ↔ paper_claim_formula := by
  constructor
  · intro h k hk
    hom_using congrArg toMat (h (ofVec k) (nz_ofVec hk))
  · intro h k hk
    apply toMat_inj
    hom_using h (toVec k) (nz_toVec hk)

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem leray_symbol_formula_locked : paper_claim_formula :=
  (intended_correspondence_formula).mp LerayClay.leray_symbol_formula

/-- The statement of `LerayClay.leray_symbol_idem`, in the development's own definitions. -/
def formal_claim_idem : Prop :=
  ∀ k : V3, NonzeroMode k →
    M3.mul (lerayMultiplier k) (lerayMultiplier k) = lerayMultiplier k

theorem intended_correspondence_idem : formal_claim_idem ↔ paper_claim_idem := by
  constructor
  · intro h k hk
    hom_using congrArg toMat (h (ofVec k) (nz_ofVec hk))
  · intro h k hk
    apply toMat_inj
    hom_using h (toVec k) (nz_toVec hk)

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem leray_symbol_idem_locked : paper_claim_idem :=
  (intended_correspondence_idem).mp LerayClay.leray_symbol_idem

/-- The statement of `LerayClay.leray_symbol_idem_all`, in the development's own definitions. -/
def formal_claim_idem_all : Prop :=
  ∀ k : V3,
    M3.mul (lerayMultiplier k) (lerayMultiplier k) = lerayMultiplier k

theorem intended_correspondence_idem_all : formal_claim_idem_all ↔ paper_claim_idem_all := by
  constructor
  · intro h k
    hom_using congrArg toMat (h (ofVec k))
  · intro h k
    apply toMat_inj
    hom_using h (toVec k)

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem leray_symbol_idem_all_locked : paper_claim_idem_all :=
  (intended_correspondence_idem_all).mp LerayClay.leray_symbol_idem_all

/-- The statement of `LerayClay.leray_symbol_symm`, in the development's own definitions. -/
def formal_claim_symm : Prop :=
  ∀ k : V3, NonzeroMode k →
    M3.transpose (lerayMultiplier k) = lerayMultiplier k

theorem intended_correspondence_symm : formal_claim_symm ↔ paper_claim_symm := by
  constructor
  · intro h k hk
    hom_using congrArg toMat (h (ofVec k) (nz_ofVec hk))
  · intro h k hk
    apply toMat_inj
    hom_using h (toVec k) (nz_toVec hk)

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem leray_symbol_symm_locked : paper_claim_symm :=
  (intended_correspondence_symm).mp LerayClay.leray_symbol_symm

/-- The statement of `LerayClay.pressure_symbol_eq_one_sub_leray`, in the development's own definitions. -/
def formal_claim_press_eq : Prop :=
  ∀ k : V3, NonzeroMode k →
    pressureSymbol k = M3.sub M3.id (lerayMultiplier k)

theorem intended_correspondence_press_eq : formal_claim_press_eq ↔ paper_claim_press_eq := by
  constructor
  · intro h k hk
    hom_using congrArg toMat (h (ofVec k) (nz_ofVec hk))
  · intro h k hk
    apply toMat_inj
    hom_using h (toVec k) (nz_toVec hk)

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem pressure_symbol_eq_one_sub_leray_locked : paper_claim_press_eq :=
  (intended_correspondence_press_eq).mp LerayClay.pressure_symbol_eq_one_sub_leray

/-- The statement of `LerayClay.leray_symbol_eq_one_add_neg_pressure`, in the development's own definitions. -/
def formal_claim_one_add_neg : Prop :=
  ∀ k : V3, NonzeroMode k →
    lerayMultiplier k = M3.add M3.id (M3.smul (-1) (pressureSymbol k))

theorem intended_correspondence_one_add_neg : formal_claim_one_add_neg ↔ paper_claim_one_add_neg := by
  constructor
  · intro h k hk
    hom_using congrArg toMat (h (ofVec k) (nz_ofVec hk))
  · intro h k hk
    apply toMat_inj
    hom_using h (toVec k) (nz_toVec hk)

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem leray_symbol_eq_one_add_neg_pressure_locked : paper_claim_one_add_neg :=
  (intended_correspondence_one_add_neg).mp LerayClay.leray_symbol_eq_one_add_neg_pressure

/-- The statement of `LerayClay.pressure_symbol_idem`, in the development's own definitions. -/
def formal_claim_press_idem : Prop :=
  ∀ k : V3, NonzeroMode k →
    M3.mul (pressureSymbol k) (pressureSymbol k) = pressureSymbol k

theorem intended_correspondence_press_idem : formal_claim_press_idem ↔ paper_claim_press_idem := by
  constructor
  · intro h k hk
    hom_using congrArg toMat (h (ofVec k) (nz_ofVec hk))
  · intro h k hk
    apply toMat_inj
    hom_using h (toVec k) (nz_toVec hk)

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem pressure_symbol_idem_locked : paper_claim_press_idem :=
  (intended_correspondence_press_idem).mp LerayClay.pressure_symbol_idem

/-- The statement of `LerayClay.leray_pressure_symbol_orthogonal`, in the development's own definitions. -/
def formal_claim_orth : Prop :=
  ∀ k : V3, NonzeroMode k →
    M3.mul (lerayMultiplier k) (pressureSymbol k) = M3.zero

theorem intended_correspondence_orth : formal_claim_orth ↔ paper_claim_orth := by
  constructor
  · intro h k hk
    hom_using congrArg toMat (h (ofVec k) (nz_ofVec hk))
  · intro h k hk
    apply toMat_inj
    hom_using h (toVec k) (nz_toVec hk)

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem leray_pressure_symbol_orthogonal_locked : paper_claim_orth :=
  (intended_correspondence_orth).mp LerayClay.leray_pressure_symbol_orthogonal

/-- The statement of `LerayClay.leray_symbol_integral_scaling`, in the development's own definitions. -/
def formal_claim_scaling : Prop :=
  ∀ k : V3, NonzeroMode k →
    M3.smul (V3.normSq k) (lerayMultiplier k) = M3.sub (M3.smul (V3.normSq k) M3.id) (M3.outer k k)

theorem intended_correspondence_scaling : formal_claim_scaling ↔ paper_claim_scaling := by
  constructor
  · intro h k hk
    hom_using congrArg toMat (h (ofVec k) (nz_ofVec hk))
  · intro h k hk
    apply toMat_inj
    hom_using h (toVec k) (nz_toVec hk)

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem leray_symbol_integral_scaling_locked : paper_claim_scaling :=
  (intended_correspondence_scaling).mp LerayClay.leray_symbol_integral_scaling

/-- The statement of `LerayClay.cross_leray_symbol`, in the development's own definitions. -/
def formal_claim_cross_left : Prop :=
  ∀ k : V3, NonzeroMode k →
    M3.mul (M3.crossMat k) (lerayMultiplier k) = M3.crossMat k

theorem intended_correspondence_cross_left : formal_claim_cross_left ↔ paper_claim_cross_left := by
  constructor
  · intro h k hk
    hom_using congrArg toMat (h (ofVec k) (nz_ofVec hk))
  · intro h k hk
    apply toMat_inj
    hom_using h (toVec k) (nz_toVec hk)

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem cross_leray_symbol_locked : paper_claim_cross_left :=
  (intended_correspondence_cross_left).mp LerayClay.cross_leray_symbol

/-- The statement of `LerayClay.leray_symbol_cross`, in the development's own definitions. -/
def formal_claim_cross_right : Prop :=
  ∀ k : V3, NonzeroMode k →
    M3.mul (lerayMultiplier k) (M3.crossMat k) = M3.crossMat k

theorem intended_correspondence_cross_right : formal_claim_cross_right ↔ paper_claim_cross_right := by
  constructor
  · intro h k hk
    hom_using congrArg toMat (h (ofVec k) (nz_ofVec hk))
  · intro h k hk
    apply toMat_inj
    hom_using h (toVec k) (nz_toVec hk)

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem leray_symbol_cross_locked : paper_claim_cross_right :=
  (intended_correspondence_cross_right).mp LerayClay.leray_symbol_cross

/-- The statement of `LerayClay.leray_symbol_commutes_laplacian`, in the development's own definitions. -/
def formal_claim_commutes_laplacian : Prop :=
  ∀ k : V3,
    M3.mul (M3.smul (-(V3.normSq k)) M3.id) (lerayMultiplier k) =
      M3.mul (lerayMultiplier k) (M3.smul (-(V3.normSq k)) M3.id)

theorem intended_correspondence_commutes_laplacian : formal_claim_commutes_laplacian ↔ paper_claim_commutes_laplacian := by
  constructor
  · intro h k
    hom_using congrArg toMat (h (ofVec k))
  · intro h k
    apply toMat_inj
    hom_using h (toVec k)

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem leray_symbol_commutes_laplacian_locked : paper_claim_commutes_laplacian :=
  (intended_correspondence_commutes_laplacian).mp LerayClay.leray_symbol_commutes_laplacian

/-- The statement of `LerayClay.leray_symbol_zero_mode`, in the development's own definitions. -/
def formal_claim_zero_mode : Prop :=
  lerayMultiplier V3.zero = M3.id

theorem intended_correspondence_zero_mode : formal_claim_zero_mode ↔ paper_claim_zero_mode := by
  constructor
  · intro h
    hom_using congrArg toMat h
  · intro h
    apply toMat_inj
    hom_using h

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem leray_symbol_zero_mode_locked : paper_claim_zero_mode :=
  (intended_correspondence_zero_mode).mp LerayClay.leray_symbol_zero_mode

/-- The statement of `LerayClay.pressure_symbol_zero_mode`, in the development's own definitions. -/
def formal_claim_pressure_zero : Prop :=
  M3.sub M3.id (lerayMultiplier V3.zero) = M3.zero

theorem intended_correspondence_pressure_zero : formal_claim_pressure_zero ↔ paper_claim_pressure_zero := by
  constructor
  · intro h
    hom_using congrArg toMat h
  · intro h
    apply toMat_inj
    hom_using h

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem pressure_symbol_zero_mode_locked : paper_claim_pressure_zero :=
  (intended_correspondence_pressure_zero).mp LerayClay.pressure_symbol_zero_mode

/-- The statement of `LerayClay.leray_symbol_idem_int`, in the development's own definitions. -/
def formal_claim_idem_int : Prop :=
  ∀ a b c : Int, NonzeroIntMode a b c →
    M3.mul (lerayMultiplier (V3.ofInts a b c)) (lerayMultiplier (V3.ofInts a b c)) =
      lerayMultiplier (V3.ofInts a b c)

theorem intended_correspondence_idem_int : formal_claim_idem_int ↔ paper_claim_idem_int := by
  constructor
  · intro h a b c hn
    hom_using congrArg toMat (h a b c hn)
  · intro h a b c hn
    apply toMat_inj
    hom_using h a b c hn

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem leray_symbol_idem_int_locked : paper_claim_idem_int :=
  (intended_correspondence_idem_int).mp LerayClay.leray_symbol_idem_int

/-- The statement of `LerayClay.leray_symbol_integral_scaling_int`, in the development's own definitions. -/
def formal_claim_scaling_int : Prop :=
  ∀ a b c : Int, NonzeroIntMode a b c →
    M3.smul (V3.normSq (V3.ofInts a b c)) (lerayMultiplier (V3.ofInts a b c)) =
      M3.sub (M3.smul (V3.normSq (V3.ofInts a b c)) M3.id)
        (M3.outer (V3.ofInts a b c) (V3.ofInts a b c))

theorem intended_correspondence_scaling_int : formal_claim_scaling_int ↔ paper_claim_scaling_int := by
  constructor
  · intro h a b c hn
    hom_using congrArg toMat (h a b c hn)
  · intro h a b c hn
    apply toMat_inj
    hom_using h a b c hn

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem leray_symbol_integral_scaling_int_locked : paper_claim_scaling_int :=
  (intended_correspondence_scaling_int).mp LerayClay.leray_symbol_integral_scaling_int

/-- The statement of `LerayClay.leray_symbol_kills_gradient`, in the development's own definitions. -/
def formal_claim_kills : Prop :=
  ∀ k : V3, NonzeroMode k →
    M3.mulVec (lerayMultiplier k) k = V3.zero

theorem intended_correspondence_kills : formal_claim_kills ↔ paper_claim_kills := by
  constructor
  · intro h k hk
    hom_using congrArg toVec (h (ofVec k) (nz_ofVec hk))
  · intro h k hk
    apply toVec_inj
    hom_using h (toVec k) (nz_toVec hk)

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem leray_symbol_kills_gradient_locked : paper_claim_kills :=
  (intended_correspondence_kills).mp LerayClay.leray_symbol_kills_gradient

/-- The statement of `LerayClay.leray_symbol_fixes_divfree`, in the development's own definitions. -/
def formal_claim_fixes : Prop :=
  ∀ k w : V3, NonzeroMode k → DivFreeMode k w →
    M3.mulVec (lerayMultiplier k) w = w

theorem intended_correspondence_fixes : formal_claim_fixes ↔ paper_claim_fixes := by
  constructor
  · intro h k w hk hw
    have hw' : DivFreeMode (ofVec k) (ofVec w) := by
      show V3.dot (ofVec k) (ofVec w) = 0
      hom_using hw
    hom_using congrArg toVec (h (ofVec k) (ofVec w) (nz_ofVec hk) hw')
  · intro h k w hk hw
    have hw' : vdot (toVec k) (toVec w) = 0 := by
      have hw0 : V3.dot k w = 0 := hw
      hom_using hw0
    apply toVec_inj
    hom_using h (toVec k) (toVec w) (nz_toVec hk) hw'

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem leray_symbol_fixes_divfree_locked : paper_claim_fixes :=
  (intended_correspondence_fixes).mp LerayClay.leray_symbol_fixes_divfree

/-- The statement of `LerayClay.leray_symbol_range_divfree`, in the development's own definitions. -/
def formal_claim_range : Prop :=
  ∀ k w : V3, NonzeroMode k →
    DivFreeMode k (M3.mulVec (lerayMultiplier k) w)

theorem intended_correspondence_range : formal_claim_range ↔ paper_claim_range := by
  constructor
  · intro h k w hk
    have h1 : V3.dot (ofVec k) (M3.mulVec (lerayMultiplier (ofVec k)) (ofVec w)) = 0 :=
      h (ofVec k) (ofVec w) (nz_ofVec hk)
    hom_using h1
  · intro h k w hk
    show V3.dot k (M3.mulVec (lerayMultiplier k) w) = 0
    hom_using h (toVec k) (toVec w) (nz_toVec hk)

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem leray_symbol_range_divfree_locked : paper_claim_range :=
  (intended_correspondence_range).mp LerayClay.leray_symbol_range_divfree

/-- The statement of `LerayClay.leray_symbol_ker`, in the development's own definitions. -/
def formal_claim_ker : Prop :=
  ∀ k w : V3, NonzeroMode k →
    (M3.mulVec (lerayMultiplier k) w = V3.zero ↔
      w = V3.smul (V3.dot k w * invNormSq k) k)

theorem intended_correspondence_ker : formal_claim_ker ↔ paper_claim_ker := by
  constructor
  · intro h k w hk
    have h1 := h (ofVec k) (ofVec w) (nz_ofVec hk)
    constructor
    · intro e
      have e' : M3.mulVec (lerayMultiplier (ofVec k)) (ofVec w) = V3.zero := by
        apply toVec_inj
        hom_using e
      hom_using congrArg toVec (h1.1 e')
    · intro e
      have e' : ofVec w = V3.smul (V3.dot (ofVec k) (ofVec w) * invNormSq (ofVec k)) (ofVec k) := by
        apply toVec_inj
        hom_using e
      hom_using congrArg toVec (h1.2 e')
  · intro h k w hk
    have h1 := h (toVec k) (toVec w) (nz_toVec hk)
    constructor
    · intro e
      have e' : mvec (Pk (toVec k)) (toVec w) = vzero := by
        hom_using congrArg toVec e
      apply toVec_inj
      hom_using h1.1 e'
    · intro e
      have e' : toVec w = vsmul (vdot (toVec k) (toVec w) / vnormSq (toVec k)) (toVec k) := by
        hom_using congrArg toVec e
      apply toVec_inj
      hom_using h1.2 e'

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem leray_symbol_ker_locked : paper_claim_ker :=
  (intended_correspondence_ker).mp LerayClay.leray_symbol_ker

/-- The statement of `LerayClay.leray_symbol_eigenvalues`, in the development's own definitions. -/
def formal_claim_eigenvalues : Prop :=
  ∀ k : V3, NonzeroMode k → ∀ c : Rat, IsEigenvalue (lerayMultiplier k) c → c = 0 ∨ c = 1

theorem intended_correspondence_eigenvalues : formal_claim_eigenvalues ↔ paper_claim_eigenvalues := by
  constructor
  · intro h k hk c hc
    exact h (ofVec k) (nz_ofVec hk) c ((isEig_leray_vec k c).2 hc)
  · intro h k hk c hc
    exact h (toVec k) (nz_toVec hk) c ((isEig_leray_iff k c).1 hc)

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem leray_symbol_eigenvalues_locked : paper_claim_eigenvalues :=
  (intended_correspondence_eigenvalues).mp LerayClay.leray_symbol_eigenvalues

/-- The statement of `LerayClay.leray_symbol_has_eigenvalue_zero`, in the development's own definitions. -/
def formal_claim_eig_zero : Prop :=
  ∀ k : V3, NonzeroMode k → IsEigenvalue (lerayMultiplier k) 0

theorem intended_correspondence_eig_zero : formal_claim_eig_zero ↔ paper_claim_eig_zero := by
  constructor
  · intro h k hk
    exact (isEig_leray_vec k 0).1 (h (ofVec k) (nz_ofVec hk))
  · intro h k hk
    exact (isEig_leray_iff k 0).2 (h (toVec k) (nz_toVec hk))

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem leray_symbol_has_eigenvalue_zero_locked : paper_claim_eig_zero :=
  (intended_correspondence_eig_zero).mp LerayClay.leray_symbol_has_eigenvalue_zero

/-- The statement of `LerayClay.leray_symbol_has_eigenvalue_one`, in the development's own definitions. -/
def formal_claim_eig_one : Prop :=
  ∀ k : V3, NonzeroMode k → IsEigenvalue (lerayMultiplier k) 1

theorem intended_correspondence_eig_one : formal_claim_eig_one ↔ paper_claim_eig_one := by
  constructor
  · intro h k hk
    exact (isEig_leray_vec k 1).1 (h (ofVec k) (nz_ofVec hk))
  · intro h k hk
    exact (isEig_leray_iff k 1).2 (h (toVec k) (nz_toVec hk))

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem leray_symbol_has_eigenvalue_one_locked : paper_claim_eig_one :=
  (intended_correspondence_eig_one).mp LerayClay.leray_symbol_has_eigenvalue_one

/-- The statement of `LerayClay.leray_symbol_spectrum`, in the development's own definitions. -/
def formal_claim_spectrum : Prop :=
  ∀ k : V3, NonzeroMode k →
    (∀ c : Rat, IsEigenvalue (lerayMultiplier k) c → c = 0 ∨ c = 1) ∧
      IsEigenvalue (lerayMultiplier k) 0 ∧ IsEigenvalue (lerayMultiplier k) 1

theorem intended_correspondence_spectrum : formal_claim_spectrum ↔ paper_claim_spectrum := by
  constructor
  · intro h k hk
    obtain ⟨a, b, c⟩ := h (ofVec k) (nz_ofVec hk)
    exact ⟨fun c' hc => a c' ((isEig_leray_vec k c').2 hc),
      (isEig_leray_vec k 0).1 b, (isEig_leray_vec k 1).1 c⟩
  · intro h k hk
    obtain ⟨a, b, c⟩ := h (toVec k) (nz_toVec hk)
    exact ⟨fun c' hc => a c' ((isEig_leray_iff k c').1 hc),
      (isEig_leray_iff k 0).2 b, (isEig_leray_iff k 1).2 c⟩

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem leray_symbol_spectrum_locked : paper_claim_spectrum :=
  (intended_correspondence_spectrum).mp LerayClay.leray_symbol_spectrum

/-- The statement of `LerayClay.leray_symbol_commutes_scalar`, in the development's own definitions. -/
def formal_claim_commutes_scalar : Prop :=
  ∀ (k : V3) (c : Rat),
    M3.mul (M3.smul c M3.id) (lerayMultiplier k) = M3.mul (lerayMultiplier k) (M3.smul c M3.id)

theorem intended_correspondence_commutes_scalar : formal_claim_commutes_scalar ↔ paper_claim_commutes_scalar := by
  constructor
  · intro h k c
    hom_using congrArg toMat (h (ofVec k) c)
  · intro h k c
    apply toMat_inj
    hom_using h (toVec k) c

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem leray_symbol_commutes_scalar_locked : paper_claim_commutes_scalar :=
  (intended_correspondence_commutes_scalar).mp LerayClay.leray_symbol_commutes_scalar

/-- The statement of `LerayClay.cross_leray_symbol_vec`, in the development's own definitions. -/
def formal_claim_cross_vec : Prop :=
  ∀ k w : V3, NonzeroMode k →
    V3.cross k (M3.mulVec (lerayMultiplier k) w) = V3.cross k w ∧
      M3.mulVec (lerayMultiplier k) (V3.cross k w) = V3.cross k w

theorem intended_correspondence_cross_vec : formal_claim_cross_vec ↔ paper_claim_cross_vec := by
  constructor
  · intro h k w hk
    obtain ⟨h1, h2⟩ := h (ofVec k) (ofVec w) (nz_ofVec hk)
    exact ⟨by hom_using congrArg toVec h1, by hom_using congrArg toVec h2⟩
  · intro h k w hk
    obtain ⟨h1, h2⟩ := h (toVec k) (toVec w) (nz_toVec hk)
    refine ⟨?_, ?_⟩
    · apply toVec_inj
      hom_using h1
    · apply toVec_inj
      hom_using h2

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem cross_leray_symbol_vec_locked : paper_claim_cross_vec :=
  (intended_correspondence_cross_vec).mp LerayClay.cross_leray_symbol_vec

/-- The statement of `LerayClay.cross_self_eq_zero`, in the development's own definitions. -/
def formal_claim_cross_self : Prop :=
  ∀ k : V3, V3.cross k k = V3.zero

theorem intended_correspondence_cross_self : formal_claim_cross_self ↔ paper_claim_cross_self := by
  constructor
  · intro h k
    hom_using congrArg toVec (h (ofVec k))
  · intro h k
    apply toVec_inj
    hom_using h (toVec k)

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem cross_self_eq_zero_locked : paper_claim_cross_self :=
  (intended_correspondence_cross_self).mp LerayClay.cross_self_eq_zero

/-- The statement of `LerayClay.dot_cross_self_eq_zero`, in the development's own definitions. -/
def formal_claim_dot_cross : Prop :=
  ∀ k w : V3, V3.dot k (V3.cross k w) = 0

theorem intended_correspondence_dot_cross : formal_claim_dot_cross ↔ paper_claim_dot_cross := by
  constructor
  · intro h k w
    hom_using h (ofVec k) (ofVec w)
  · intro h k w
    hom_using h (toVec k) (toVec w)

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem dot_cross_self_eq_zero_locked : paper_claim_dot_cross :=
  (intended_correspondence_dot_cross).mp LerayClay.dot_cross_self_eq_zero

/-- The statement of `LerayClay.crossMat_mulVec`, in the development's own definitions. -/
def formal_claim_crossmat : Prop :=
  ∀ k w : V3, M3.mulVec (M3.crossMat k) w = V3.cross k w

theorem intended_correspondence_crossmat : formal_claim_crossmat ↔ paper_claim_crossmat := by
  constructor
  · intro h k w
    hom_using congrArg toVec (h (ofVec k) (ofVec w))
  · intro h k w
    apply toVec_inj
    hom_using h (toVec k) (toVec w)

/-- Public theorem: the locked paper statement, obtained only by transport across the lock. -/
theorem crossMat_mulVec_locked : paper_claim_crossmat :=
  (intended_correspondence_crossmat).mp LerayClay.crossMat_mulVec

end LerayClay.Semantics
