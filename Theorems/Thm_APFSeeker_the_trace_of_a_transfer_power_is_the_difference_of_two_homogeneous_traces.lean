/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_trace_of_a_transfer_power_is_the_difference_of_two_homogeneous_traces
title: The trace of a two-component transfer power
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 116 home-gain calculation and the original Paper 6 relay.
status: Matrix identity over a commutative ring.
statement: For each m the ordinary trace at power m+2 is the degree m+2 homogeneous trace less the determinant times the degree m homogeneous trace.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheDiagonalCoefficientsOfTheHomogeneousTransfer
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

set_option autoImplicit false

noncomputable section
namespace Seeker.Character118

open Polynomial
open scoped BigOperators
variable {R : Type*} [CommRing R]
local notation "M₂" => Matrix (Fin 2) (Fin 2) R

private theorem trace_eq_tally (A : M₂) (n : ℕ) : (Sym118.mat n A).trace = tally A n := by
  change ∑ j : Fin (n+1), entry A n j.val = _
  exact Fin.sum_univ_eq_sum_range (fun j => entry A n j) (n+1)

private theorem column_left (A : M₂) {n j : ℕ} (h : j ≤ n) :
    column A (n+1) j = Sym118.lin A 0 * column A n j := by
  unfold column
  rw [show n+1-j = (n-j)+1 by omega, pow_succ']
  ring

private theorem column_right (A : M₂) {n j : ℕ} (h : j ≤ n) :
    column A (n+1) (j+1) = Sym118.lin A 1 * column A n j := by
  unfold column
  rw [show n+1-(j+1) = n-j by omega, pow_succ']
  ring

private theorem coeff_linear_succ (a b : R) (P : R[X]) (j : ℕ) :
    ((C a + C b * X)*P).coeff (j+1) = a*P.coeff (j+1) + b*P.coeff j := by
  rw [add_mul, show C b * X * P = C b * (P * X) by ring]
  simp [Polynomial.coeff_mul_X]

private theorem coeff_linear_zero (a b : R) (P : R[X]) :
    ((C a + C b * X)*P).coeff 0 = a*P.coeff 0 := by simp

private theorem interior (A : M₂) (m j : ℕ) (hj : j ≤ m) :
    entry A (m+2) (j+1) =
      A 0 0 * entry A (m+1) (j+1) + A 1 1 * entry A (m+1) j -
      A.det * entry A m j := by
  unfold entry
  rw [column_left A (show j+1 ≤ m+1 by omega), Sym118.lin, coeff_linear_succ]
  have e : (C (A 1 0) * column A (m+1) (j+1) - C (A 1 1) * column A (m+1) j)
      = C (-A.det) * column A m j := by
    rw [column_right A hj, column_left A hj, Matrix.det_fin_two, Sym118.lin, Sym118.lin]
    simp only [map_neg, map_sub, map_mul]
    ring
  have hc := congrArg (fun p : R[X] => p.coeff j) e
  simp only [coeff_sub, coeff_C_mul, neg_mul] at hc
  linear_combination hc

private theorem bottom (A : M₂) (n : ℕ) :
    entry A (n+1) 0 = A 0 0 * entry A n 0 := by
  unfold entry
  rw [column_left A (Nat.zero_le _), Sym118.lin, coeff_linear_zero]

private theorem top (A : M₂) (n : ℕ) :
    entry A (n+1) (n+1) = A 1 1 * entry A n n := by
  unfold entry
  rw [column_right A (Nat.le_refl _), Sym118.lin, coeff_linear_succ]
  have hl : (Sym118.lin A 1).natDegree ≤ 1 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    · exact by simpa using (Polynomial.natDegree_C_mul_X_pow_le (A 1 1) 1)
  have hcol : (column A n n).natDegree ≤ n := by
    simp only [column, Nat.sub_self, pow_zero, one_mul]
    exact Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left n hl)
  simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show (column A n n).natDegree < n+1 by omega)]

private theorem tally_rec (A : M₂) (m : ℕ) :
    tally A (m+2) = A.trace * tally A (m+1) - A.det * tally A m := by
  let I := Finset.range (m+1)
  have bd : tally A (m+2) = entry A (m+2) 0 +
      (∑ j ∈ I, entry A (m+2) (j+1)) + entry A (m+2) (m+2) := by
    unfold tally I
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    ring
  have upper : tally A (m+1) = entry A (m+1) 0 + (∑ j ∈ I, entry A (m+1) (j+1)) := by
    unfold tally I
    rw [Finset.sum_range_succ']
    ring
  have lower : tally A (m+1) = (∑ j ∈ I, entry A (m+1) j) + entry A (m+1) (m+1) :=
    Finset.sum_range_succ _ _
  have hi : (∑ j ∈ I, entry A (m+2) (j+1)) =
      A 0 0 * (∑ j ∈ I, entry A (m+1) (j+1)) +
      A 1 1 * (∑ j ∈ I, entry A (m+1) j) - A.det * tally A m := by
    simp only [tally, I, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j hj => interior A m j (by simpa [I] using hj))
  rw [bd, bottom, top, hi, Matrix.trace_fin_two, add_mul]
  nth_rw 1 [upper]
  nth_rw 1 [lower]
  ring

private theorem power_rec (A : M₂) (n : ℕ) :
    (A^(n+2)).trace = A.trace * (A^(n+1)).trace - A.det * (A^n).trace := by
  have square : A ^ 2 = A.trace • A - A.det • (1 : M₂) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
  calc
    _ = ((A^n) * (A^2)).trace := by rw [pow_add]
    _ = (A.trace • A^(n+1) - A.det • A^n).trace := by
      rw [square, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_one, pow_succ]
    _ = _ := by simp [Matrix.trace_sub, Matrix.trace_smul]

private theorem tally_zero (A : M₂) : tally A 0 = 1 := by simp [tally, entry, column]

private theorem tally_one (A : M₂) : tally A 1 = A.trace := by
  simp [tally, Finset.sum_range_succ, entry, column, Sym118.lin, Matrix.trace_fin_two]

/-- The trace of the matrix power as a difference of homogeneous traces. -/
theorem trace_difference (A : Matrix (Fin 2) (Fin 2) R) (m : ℕ) :
    (A^(m+2)).trace = (Sym118.mat (m+2) A).trace - A.det * (Sym118.mat m A).trace := by
  simp only [trace_eq_tally]
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [power_rec A 0, tally_rec A 0, tally_one, tally_zero]
    simp [Matrix.trace_fin_two]
    ring
  | one =>
    rw [power_rec A 1, tally_rec A 1, power_rec A 0, tally_rec A 0, tally_one, tally_zero]
    simp [Matrix.trace_fin_two]
    ring
  | more n h₀ h₁ =>
    rw [power_rec A (n+2), tally_rec A (n+2), show n+2+1=n+1+2 by omega, h₁, h₀,
      tally_rec A n]
    ring

end Seeker.Character118
