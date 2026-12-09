/-
Author: Benjamin Stanley Frohman
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Benjamin Stanley Frohman.
(AI assistance: Grok AI assisted with drafting and review; it is not a co-author.)

`LerayClay.Basic`: minimal, Mathlib-free linear algebra over `Rat` in dimension 3.

Vectors are `V3`; 3x3 matrices are `M3` (three rows).  Everything here is plain
definitions; the only tactic used for identities is `grind` (commutative-ring /
field normalisation in core Lean).
-/
namespace LerayClay

/-- A vector of `ℚ³` (a Fourier-mode vector, or a value of a Fourier coefficient). -/
structure V3 where
  x : Rat
  y : Rat
  z : Rat
  deriving DecidableEq

/-- A `3 × 3` matrix over `ℚ`, stored as three rows. -/
structure M3 where
  r1 : V3
  r2 : V3
  r3 : V3

namespace V3

@[ext] theorem ext' {a b : V3} (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a; cases b; simp_all

def zero : V3 := ⟨0, 0, 0⟩
def add (a b : V3) : V3 := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
def sub (a b : V3) : V3 := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩
def smul (c : Rat) (a : V3) : V3 := ⟨c * a.x, c * a.y, c * a.z⟩
/-- Euclidean dot product `a · b`. -/
def dot (a b : V3) : Rat := a.x * b.x + a.y * b.y + a.z * b.z
/-- Cross product `a × b`. -/
def cross (a b : V3) : V3 :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩
/-- `|k|² = k · k`. -/
def normSq (a : V3) : Rat := dot a a
/-- The integer vector `(a, b, c)` viewed in `ℚ³` (a Fourier mode `k ∈ ℤ³`). -/
def ofInts (a b c : Int) : V3 := ⟨(a : Rat), (b : Rat), (c : Rat)⟩

end V3

namespace M3

def id : M3 := ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩⟩
def zero : M3 := ⟨V3.zero, V3.zero, V3.zero⟩
def add (A B : M3) : M3 := ⟨V3.add A.r1 B.r1, V3.add A.r2 B.r2, V3.add A.r3 B.r3⟩
def sub (A B : M3) : M3 := ⟨V3.sub A.r1 B.r1, V3.sub A.r2 B.r2, V3.sub A.r3 B.r3⟩
def smul (c : Rat) (A : M3) : M3 := ⟨V3.smul c A.r1, V3.smul c A.r2, V3.smul c A.r3⟩
def transpose (A : M3) : M3 :=
  ⟨⟨A.r1.x, A.r2.x, A.r3.x⟩, ⟨A.r1.y, A.r2.y, A.r3.y⟩, ⟨A.r1.z, A.r2.z, A.r3.z⟩⟩
/-- Matrix–vector product `A w`. -/
def mulVec (A : M3) (w : V3) : V3 := ⟨V3.dot A.r1 w, V3.dot A.r2 w, V3.dot A.r3 w⟩
/-- Matrix product `A B`. -/
def mul (A B : M3) : M3 :=
  let Bt := transpose B
  ⟨⟨V3.dot A.r1 Bt.r1, V3.dot A.r1 Bt.r2, V3.dot A.r1 Bt.r3⟩,
   ⟨V3.dot A.r2 Bt.r1, V3.dot A.r2 Bt.r2, V3.dot A.r2 Bt.r3⟩,
   ⟨V3.dot A.r3 Bt.r1, V3.dot A.r3 Bt.r2, V3.dot A.r3 Bt.r3⟩⟩
/-- Outer product `a bᵀ`. -/
def outer (a b : V3) : M3 :=
  ⟨⟨a.x * b.x, a.x * b.y, a.x * b.z⟩,
   ⟨a.y * b.x, a.y * b.y, a.y * b.z⟩,
   ⟨a.z * b.x, a.z * b.y, a.z * b.z⟩⟩
/-- The matrix of `w ↦ k × w`. -/
def crossMat (k : V3) : M3 :=
  ⟨⟨0, -k.z, k.y⟩, ⟨k.z, 0, -k.x⟩, ⟨-k.y, k.x, 0⟩⟩

@[ext] theorem ext' {A B : M3} (h1 : A.r1 = B.r1) (h2 : A.r2 = B.r2) (h3 : A.r3 = B.r3) :
    A = B := by
  cases A; cases B; simp_all

end M3

end LerayClay
