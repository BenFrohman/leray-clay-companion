/-
Author: Benjamin Stanley Frohman
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Benjamin Stanley Frohman.
(AI assistance: Grok AI assisted with drafting and review; it is not a co-author.)

`LerayClay.Symbol`: the finite-dimensional (Fourier-symbol) content of Sections 1-2 of the
companion note "The Leray--Helmholtz Projection and the Clay Navier--Stokes Problem on T^3".

Scope.  For a Fourier mode `k` (here any `k ∈ ℚ³`, in particular every `k ∈ ℤ³`) the Leray
multiplier is the `3 × 3` matrix
  `P_k = I - k kᵀ / |k|²`   (`k ≠ 0`),     `P_0 = I`.
This file proves, *unconditionally and exactly*, the algebraic identities satisfied by these
matrices.  It does **not** prove any analytic statement (bounds on `H^s`, the spectrum of the
operator `ℙ` on `L²(𝕋³)`, Navier--Stokes, Clay, BKM, Onsager): those remain classical results
cited in the note.

Conventions for the differential operators' symbols.  With `∂_j ↔ i k_j` we have
`∇ ↔ i k`, `div ↔ i kᵀ`, `Δ ↔ -|k|²`, `curl ↔ i (k ×)`.  The two factors `i` in
`∇ Δ⁻¹ div` multiply to `i·i = -1` and cancel against the `-1` of `Δ ↔ -|k|²`; this
bookkeeping is done by hand in the note, and the real matrix `k kᵀ/|k|²` is what is defined
here as `pressureSymbol`.  The scalar `i` in the curl symbol commutes with every matrix, so
the curl relations are proved for the real matrix `crossMat k` of `w ↦ k × w`.
-/
import LerayClay.Basic

namespace LerayClay

open V3 M3

/-! ### Named hypotheses (each is a `Prop` passed as an explicit argument) -/

/-- The mode `k` is not the zero mode. -/
def NonzeroMode (k : V3) : Prop := k ≠ V3.zero

/-- The Fourier coefficient `w` is divergence-free at mode `k`, i.e. `k · w = 0`. -/
def DivFreeMode (k w : V3) : Prop := V3.dot k w = 0

/-- The integer mode `(a, b, c) ∈ ℤ³` is not `(0, 0, 0)`. -/
def NonzeroIntMode (a b c : Int) : Prop := ¬ (a = 0 ∧ b = 0 ∧ c = 0)

/-- `c` is an eigenvalue of the matrix `A` (with a nonzero eigenvector). -/
def IsEigenvalue (A : M3) (c : Rat) : Prop := ∃ w : V3, w ≠ V3.zero ∧ A.mulVec w = V3.smul c w

/-! ### Definitions -/

/-- `1 / |k|²` (kept as a named scalar so that proofs treat it as an atom). -/
def invNormSq (k : V3) : Rat := (V3.normSq k)⁻¹

/-- Symbol of `-∇(-Δ)⁻¹ div = ∇ Δ⁻¹ div`, namely `k kᵀ / |k|²`. -/
def pressureSymbol (k : V3) : M3 := M3.smul (invNormSq k) (M3.outer k k)

/-- The Leray multiplier `P_k`: the identity at `k = 0`, and `I - k kᵀ/|k|²` for `k ≠ 0`. -/
def lerayMultiplier (k : V3) : M3 :=
  if k = V3.zero then M3.id else M3.sub M3.id (pressureSymbol k)

/-! ### Elementary facts -/

theorem sq_nonneg' (x : Rat) : 0 ≤ x * x := by
  rcases (Rat.le_total : 0 ≤ x ∨ x ≤ 0) with h | h
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -x := by grind
    have := Rat.mul_nonneg h' h'
    grind

theorem mul_self_eq_zero' (x : Rat) (h : x * x = 0) : x = 0 := by grind

theorem normSq_eq_zero_iff (k : V3) : V3.normSq k = 0 ↔ k = V3.zero := by
  constructor
  · intro h
    have hx := sq_nonneg' k.x
    have hy := sq_nonneg' k.y
    have hz := sq_nonneg' k.z
    unfold V3.normSq V3.dot at h
    apply V3.ext'
    · exact mul_self_eq_zero' _ (by grind)
    · exact mul_self_eq_zero' _ (by grind)
    · exact mul_self_eq_zero' _ (by grind)
  · intro h; subst h; simp [V3.normSq, V3.dot, V3.zero] <;> grind

theorem normSq_ne_zero (k : V3) (hk : NonzeroMode k) : V3.normSq k ≠ 0 :=
  fun h => hk ((normSq_eq_zero_iff k).1 h)

/-- `|k|² · (1/|k|²) = 1`, in expanded form (the form used by all proofs below). -/
theorem invNormSq_spec (k : V3) (hk : NonzeroMode k) :
    (k.x * k.x + k.y * k.y + k.z * k.z) * invNormSq k = 1 := by
  have h := normSq_ne_zero k hk
  unfold invNormSq
  have h' : k.x * k.x + k.y * k.y + k.z * k.z ≠ 0 := h
  show (V3.normSq k) * (V3.normSq k)⁻¹ = 1
  grind

/-- On a nonzero mode, the multiplier is `I - k kᵀ / |k|²`. -/
theorem leray_symbol_formula (k : V3) (hk : NonzeroMode k) :
    lerayMultiplier k = M3.sub M3.id (pressureSymbol k) := by
  unfold lerayMultiplier
  rw [if_neg hk]

/-- **The `k = 0` mode of the Leray multiplier is the identity.** -/
theorem leray_symbol_zero_mode : lerayMultiplier V3.zero = M3.id := by
  simp [lerayMultiplier]

/-! ### Section 1: the multiplier is an orthogonal projection (`ℙ² = ℙ`, `ℙ* = ℙ`, `ℙ∇p = 0`) -/

/-- Unfold all matrix/vector operations and close the resulting scalar identities with `grind`
(commutative-ring normalisation modulo the hypothesis `hinv : |k|² · n = 1`). -/
local macro "mat_close" : tactic =>
  `(tactic| (apply M3.ext' <;> apply V3.ext' <;>
    simp [M3.mul, M3.mulVec, M3.sub, M3.add, M3.id, M3.zero, M3.smul, M3.outer, M3.transpose,
      M3.crossMat, V3.dot, V3.sub, V3.add, V3.smul, V3.zero, V3.normSq, V3.cross] <;> grind))

/-- **`P_k² = P_k`** for `k ≠ 0` (idempotence; `ℙ² = ℙ`). -/
theorem leray_symbol_idem (k : V3) (hk : NonzeroMode k) :
    M3.mul (lerayMultiplier k) (lerayMultiplier k) = lerayMultiplier k := by
  have hinv := invNormSq_spec k hk
  rw [leray_symbol_formula k hk]
  unfold pressureSymbol
  generalize invNormSq k = n at *
  mat_close

/-- `P_k² = P_k` for *every* mode, including `k = 0`. -/
theorem leray_symbol_idem_all (k : V3) :
    M3.mul (lerayMultiplier k) (lerayMultiplier k) = lerayMultiplier k := by
  by_cases hk : k = V3.zero
  · subst hk; rw [leray_symbol_zero_mode]; mat_close
  · exact leray_symbol_idem k hk

/-- **`P_kᵀ = P_k`** for `k ≠ 0` (self-adjointness; `ℙ* = ℙ`). -/
theorem leray_symbol_symm (k : V3) (hk : NonzeroMode k) :
    M3.transpose (lerayMultiplier k) = lerayMultiplier k := by
  rw [leray_symbol_formula k hk]
  unfold pressureSymbol
  generalize invNormSq k = n
  mat_close

/-- **`P_k k = 0`** for `k ≠ 0` (`ℙ ∇p = 0`: gradients are annihilated). -/
theorem leray_symbol_kills_gradient (k : V3) (hk : NonzeroMode k) :
    M3.mulVec (lerayMultiplier k) k = V3.zero := by
  have hinv := invNormSq_spec k hk
  rw [leray_symbol_formula k hk]
  unfold pressureSymbol
  generalize invNormSq k = n at *
  apply V3.ext' <;> simp [M3.mulVec, M3.sub, M3.id, M3.smul, M3.outer, V3.dot, V3.sub, V3.smul,
    V3.zero] <;> grind

/-- **`P_k w = w` whenever `k · w = 0`** (divergence-free fields are fixed). -/
theorem leray_symbol_fixes_divfree (k w : V3) (hk : NonzeroMode k) (hw : DivFreeMode k w) :
    M3.mulVec (lerayMultiplier k) w = w := by
  rw [leray_symbol_formula k hk]
  unfold pressureSymbol
  unfold DivFreeMode V3.dot at hw
  generalize invNormSq k = n
  apply V3.ext' <;> simp [M3.mulVec, M3.sub, M3.id, M3.smul, M3.outer, V3.dot, V3.sub, V3.smul] <;>
    grind

/-- The range of `P_k` consists of divergence-free coefficients: `k · (P_k w) = 0`. -/
theorem leray_symbol_range_divfree (k w : V3) (hk : NonzeroMode k) :
    DivFreeMode k (M3.mulVec (lerayMultiplier k) w) := by
  have hinv := invNormSq_spec k hk
  rw [leray_symbol_formula k hk]
  unfold DivFreeMode pressureSymbol
  generalize invNormSq k = n at *
  simp [M3.mulVec, M3.sub, M3.id, M3.smul, M3.outer, V3.dot, V3.sub, V3.smul]
  grind

/-- `P_k w = 0` exactly when `w` lies on the line spanned by `k`: `w = ((k·w)/|k|²) k`. -/
theorem leray_symbol_ker (k w : V3) (hk : NonzeroMode k) :
    M3.mulVec (lerayMultiplier k) w = V3.zero ↔
      w = V3.smul (V3.dot k w * invNormSq k) k := by
  have hinv := invNormSq_spec k hk
  rw [leray_symbol_formula k hk]
  unfold pressureSymbol
  generalize invNormSq k = n at *
  constructor
  · intro e
    have e1 := congrArg V3.x e
    have e2 := congrArg V3.y e
    have e3 := congrArg V3.z e
    simp [M3.mulVec, M3.sub, M3.id, M3.smul, M3.outer, V3.dot, V3.sub, V3.smul, V3.zero]
      at e1 e2 e3
    apply V3.ext' <;> simp [V3.dot, V3.smul] <;> grind
  · intro e
    have e1 := congrArg V3.x e
    have e2 := congrArg V3.y e
    have e3 := congrArg V3.z e
    simp [V3.dot, V3.smul] at e1 e2 e3
    apply V3.ext' <;>
      simp [M3.mulVec, M3.sub, M3.id, M3.smul, M3.outer, V3.dot, V3.sub, V3.smul, V3.zero] <;> grind

/-! ### Section 2: spectrum of the symbol -/

theorem mulVec_smul (A : M3) (c : Rat) (u : V3) :
    M3.mulVec A (V3.smul c u) = V3.smul c (M3.mulVec A u) := by
  apply V3.ext' <;> simp [M3.mulVec, V3.smul, V3.dot] <;> grind

theorem mulVec_mul (A B : M3) (u : V3) :
    M3.mulVec (M3.mul A B) u = M3.mulVec A (M3.mulVec B u) := by
  apply V3.ext' <;> simp [M3.mulVec, M3.mul, M3.transpose, V3.dot] <;> grind

/-- Every eigenvalue of `P_k` is `0` or `1`. -/
theorem leray_symbol_eigenvalues (k : V3) (hk : NonzeroMode k) (c : Rat)
    (hc : IsEigenvalue (lerayMultiplier k) c) : c = 0 ∨ c = 1 := by
  obtain ⟨w, hw, e⟩ := hc
  -- P (P w) = P w together with P w = c w gives c (c - 1) w = 0.
  have h2 : M3.mulVec (lerayMultiplier k) (M3.mulVec (lerayMultiplier k) w)
      = M3.mulVec (lerayMultiplier k) w := by
    rw [← mulVec_mul, leray_symbol_idem k hk]
  rw [e, mulVec_smul, e] at h2
  have f1 := congrArg V3.x h2
  have f2 := congrArg V3.y h2
  have f3 := congrArg V3.z h2
  simp [V3.smul] at f1 f2 f3
  have hne : w.x ≠ 0 ∨ w.y ≠ 0 ∨ w.z ≠ 0 := by
    by_cases hx : w.x = 0
    · by_cases hy : w.y = 0
      · by_cases hz : w.z = 0
        · exact absurd (V3.ext' hx hy hz) hw
        · exact Or.inr (Or.inr hz)
      · exact Or.inr (Or.inl hy)
    · exact Or.inl hx
  rcases hne with h | h | h <;> grind

/-- `0` is an eigenvalue of `P_k` (eigenvector `k`). -/
theorem leray_symbol_has_eigenvalue_zero (k : V3) (hk : NonzeroMode k) :
    IsEigenvalue (lerayMultiplier k) 0 := by
  refine ⟨k, hk, ?_⟩
  rw [leray_symbol_kills_gradient k hk]
  apply V3.ext' <;> simp [V3.smul, V3.zero]

/-- `1` is an eigenvalue of `P_k`: there is a nonzero `w` with `k · w = 0`. -/
theorem leray_symbol_has_eigenvalue_one (k : V3) (hk : NonzeroMode k) :
    IsEigenvalue (lerayMultiplier k) 1 := by
  have ex : ∃ w : V3, w ≠ V3.zero ∧ DivFreeMode k w := by
    by_cases h : k.x = 0 ∧ k.y = 0
    · refine ⟨⟨1, 0, 0⟩, ?_, ?_⟩
      · intro e; have := congrArg V3.x e; simp [V3.zero] at this
      · unfold DivFreeMode V3.dot; simp [h.1] <;> grind
    · refine ⟨⟨-k.y, k.x, 0⟩, ?_, ?_⟩
      · intro e
        have e1 := congrArg V3.x e; have e2 := congrArg V3.y e
        simp [V3.zero] at e1 e2
        grind
      · unfold DivFreeMode V3.dot; simp; grind
  obtain ⟨w, hw, hd⟩ := ex
  refine ⟨w, hw, ?_⟩
  rw [leray_symbol_fixes_divfree k w hk hd]
  apply V3.ext' <;> simp [V3.smul]

/-- **Spectrum of the symbol**: for `k ≠ 0`, the eigenvalues of `P_k` are exactly `0` and `1`. -/
theorem leray_symbol_spectrum (k : V3) (hk : NonzeroMode k) :
    (∀ c : Rat, IsEigenvalue (lerayMultiplier k) c → c = 0 ∨ c = 1) ∧
      IsEigenvalue (lerayMultiplier k) 0 ∧ IsEigenvalue (lerayMultiplier k) 1 :=
  ⟨leray_symbol_eigenvalues k hk, leray_symbol_has_eigenvalue_zero k hk,
    leray_symbol_has_eigenvalue_one k hk⟩

/-! ### Pressure identity -/

/-- **Pressure identity at the symbol level**: `I - P_k = k kᵀ/|k|²`, i.e.
`-∇(-Δ)⁻¹ div = ∇ Δ⁻¹ div = I - ℙ`. -/
theorem pressure_symbol_eq_one_sub_leray (k : V3) (hk : NonzeroMode k) :
    pressureSymbol k = M3.sub M3.id (lerayMultiplier k) := by
  rw [leray_symbol_formula k hk]
  unfold pressureSymbol
  generalize invNormSq k = n
  mat_close

/-- Equivalently `P_k = I + (-1)·(k kᵀ/|k|²)`, the symbol form of `ℙ v = v + ∇(-Δ)⁻¹ div v`
(the symbol of `∇(-Δ)⁻¹ div` is `-k kᵀ/|k|²`). -/
theorem leray_symbol_eq_one_add_neg_pressure (k : V3) (hk : NonzeroMode k) :
    lerayMultiplier k = M3.add M3.id (M3.smul (-1) (pressureSymbol k)) := by
  rw [leray_symbol_formula k hk]
  unfold pressureSymbol
  generalize invNormSq k = n
  mat_close

/-- Integer scaling form: `|k|² · P_k = |k|² I - k kᵀ` (all entries integral when `k ∈ ℤ³`). -/
theorem leray_symbol_integral_scaling (k : V3) (hk : NonzeroMode k) :
    M3.smul (V3.normSq k) (lerayMultiplier k)
      = M3.sub (M3.smul (V3.normSq k) M3.id) (M3.outer k k) := by
  have hinv := invNormSq_spec k hk
  rw [leray_symbol_formula k hk]
  unfold pressureSymbol
  generalize invNormSq k = n at *
  mat_close

/-- At the zero mode both `∇Δ⁻¹ div` (taken to be `0` there) and `I - P_0` vanish:
`I - P_0 = 0`. -/
theorem pressure_symbol_zero_mode : M3.sub M3.id (lerayMultiplier V3.zero) = M3.zero := by
  rw [leray_symbol_zero_mode]
  mat_close

/-- The pressure symbol is the complementary projection: `Π_k² = Π_k`. -/
theorem pressure_symbol_idem (k : V3) (hk : NonzeroMode k) :
    M3.mul (pressureSymbol k) (pressureSymbol k) = pressureSymbol k := by
  have hinv := invNormSq_spec k hk
  unfold pressureSymbol
  generalize invNormSq k = n at *
  mat_close

/-- `P_k Π_k = 0`: the Leray and pressure symbols are mutually orthogonal projections. -/
theorem leray_pressure_symbol_orthogonal (k : V3) (hk : NonzeroMode k) :
    M3.mul (lerayMultiplier k) (pressureSymbol k) = M3.zero := by
  have hinv := invNormSq_spec k hk
  rw [leray_symbol_formula k hk]
  unfold pressureSymbol
  generalize invNormSq k = n at *
  mat_close

/-! ### Commutation with the Laplacian (a scalar symbol) -/

/-- `P_k` commutes with every scalar multiple of the identity; in particular with the symbol
`-|k|² I` of `Δ`. -/
theorem leray_symbol_commutes_scalar (k : V3) (c : Rat) :
    M3.mul (M3.smul c M3.id) (lerayMultiplier k) = M3.mul (lerayMultiplier k) (M3.smul c M3.id) := by
  by_cases hk : k = V3.zero
  · subst hk; rw [leray_symbol_zero_mode]; mat_close
  · rw [leray_symbol_formula k hk]
    unfold pressureSymbol
    generalize invNormSq k = n
    mat_close

theorem leray_symbol_commutes_laplacian (k : V3) :
    M3.mul (M3.smul (-(V3.normSq k)) M3.id) (lerayMultiplier k)
      = M3.mul (lerayMultiplier k) (M3.smul (-(V3.normSq k)) M3.id) :=
  leray_symbol_commutes_scalar k _

/-! ### Curl relations: `curl ℙ = ℙ curl = curl` -/

/-- `k × k = 0`  (`curl ∇ = 0`). -/
theorem cross_self_eq_zero (k : V3) : V3.cross k k = V3.zero := by
  apply V3.ext' <;> simp [V3.cross, V3.zero] <;> grind

/-- `k · (k × w) = 0`  (`div curl = 0`). -/
theorem dot_cross_self_eq_zero (k w : V3) : V3.dot k (V3.cross k w) = 0 := by
  simp [V3.dot, V3.cross]; grind

/-- The matrix `crossMat k` implements `w ↦ k × w`. -/
theorem crossMat_mulVec (k w : V3) : M3.mulVec (M3.crossMat k) w = V3.cross k w := by
  apply V3.ext' <;> simp [M3.mulVec, M3.crossMat, V3.dot, V3.cross] <;> grind

/-- **`curl ∘ ℙ = curl` at the symbol level:** `(k ×) P_k = (k ×)` for `k ≠ 0`. -/
theorem cross_leray_symbol (k : V3) (hk : NonzeroMode k) :
    M3.mul (M3.crossMat k) (lerayMultiplier k) = M3.crossMat k := by
  have hinv := invNormSq_spec k hk
  rw [leray_symbol_formula k hk]
  unfold pressureSymbol
  generalize invNormSq k = n at *
  mat_close

/-- **`ℙ ∘ curl = curl` at the symbol level:** `P_k (k ×) = (k ×)` for `k ≠ 0`. -/
theorem leray_symbol_cross (k : V3) (hk : NonzeroMode k) :
    M3.mul (lerayMultiplier k) (M3.crossMat k) = M3.crossMat k := by
  have hinv := invNormSq_spec k hk
  rw [leray_symbol_formula k hk]
  unfold pressureSymbol
  generalize invNormSq k = n at *
  mat_close

/-- Vector form of the curl relations: `k × (P_k w) = k × w` and `P_k (k × w) = k × w`. -/
theorem cross_leray_symbol_vec (k w : V3) (hk : NonzeroMode k) :
    V3.cross k (M3.mulVec (lerayMultiplier k) w) = V3.cross k w ∧
    M3.mulVec (lerayMultiplier k) (V3.cross k w) = V3.cross k w := by
  refine ⟨?_, ?_⟩
  · rw [← crossMat_mulVec, ← crossMat_mulVec, ← mulVec_mul, cross_leray_symbol k hk]
  · exact leray_symbol_fixes_divfree k _ hk (dot_cross_self_eq_zero k w)

/-! ### Integer modes `k ∈ ℤ³` -/

theorem nonzeroMode_of_int (a b c : Int) (h : NonzeroIntMode a b c) :
    NonzeroMode (V3.ofInts a b c) := by
  intro e
  have e1 := congrArg V3.x e
  have e2 := congrArg V3.y e
  have e3 := congrArg V3.z e
  simp [V3.ofInts, V3.zero] at e1 e2 e3
  exact h ⟨e1, e2, e3⟩

/-- `P_k² = P_k` for every nonzero integer mode `k ∈ ℤ³ \ {0}`. -/
theorem leray_symbol_idem_int (a b c : Int) (h : NonzeroIntMode a b c) :
    M3.mul (lerayMultiplier (V3.ofInts a b c)) (lerayMultiplier (V3.ofInts a b c))
      = lerayMultiplier (V3.ofInts a b c) :=
  leray_symbol_idem _ (nonzeroMode_of_int a b c h)

/-- `|k|² P_k = |k|² I - k kᵀ` for `k ∈ ℤ³ \ {0}`, with all matrix entries on the right
integers (cast into `ℚ`). -/
theorem leray_symbol_integral_scaling_int (a b c : Int) (h : NonzeroIntMode a b c) :
    M3.smul (V3.normSq (V3.ofInts a b c)) (lerayMultiplier (V3.ofInts a b c))
      = M3.sub (M3.smul (V3.normSq (V3.ofInts a b c)) M3.id)
          (M3.outer (V3.ofInts a b c) (V3.ofInts a b c)) :=
  leray_symbol_integral_scaling _ (nonzeroMode_of_int a b c h)

end LerayClay
