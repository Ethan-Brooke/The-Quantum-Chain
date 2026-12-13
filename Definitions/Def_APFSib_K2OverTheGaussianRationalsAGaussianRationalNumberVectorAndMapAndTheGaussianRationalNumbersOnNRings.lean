/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_K2OverTheGaussianRationalsAGaussianRationalNumberVectorAndMapAndTheGaussianRationalNumbersOnNRings
title: For K2 over the Gaussian rationals: a Gaussian rational number, number on the n rings and map, and the
 Gaussian rational numbers on the n rings
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 08:17: "2", to Sib's offer in MSG sib 401 (filed 08:16): test whether K2's readout ends hold
 with numbers in the Gaussian rationals in place of the complex numbers.
status: SUPPLIED definitions. Nothing here is an input.
statement: in words.
 1. IsGaussRat z: z is a plus b i for rationals a and b.
 2. IsGaussRatVec x: every ring's entry of x is a Gaussian rational.
 3. IsGaussRatMat M: every entry of M is a Gaussian rational.
 4. gq q: the Gaussian rational with parts q.
 5. gvec q: the number on the n rings with Gaussian rational parts q, ring by ring.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

set_option autoImplicit false

namespace APFSib.K2OverGaussRat

/-- 1. A Gaussian rational number. -/
def IsGaussRat (z : ℂ) : Prop := ∃ a b : ℚ, z = (a : ℂ) + (b : ℂ) * Complex.I

/-- 2. A number on the n rings whose every ring's entry is a Gaussian rational. -/
def IsGaussRatVec {n : ℕ} (x : Fin n → ℂ) : Prop := ∀ k, IsGaussRat (x k)

/-- 3. A map whose every entry is a Gaussian rational. -/
def IsGaussRatMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop := ∀ a b, IsGaussRat (M a b)

/-- 4. The Gaussian rational with parts `q`. -/
noncomputable def gq (q : ℚ × ℚ) : ℂ := (q.1 : ℂ) + (q.2 : ℂ) * Complex.I

/-- 5. The number on the n rings with Gaussian rational parts `q`, ring by ring. -/
noncomputable def gvec {n : ℕ} (q : Fin n → ℚ × ℚ) : Fin n → ℂ := fun k => gq (q k)

end APFSib.K2OverGaussRat
