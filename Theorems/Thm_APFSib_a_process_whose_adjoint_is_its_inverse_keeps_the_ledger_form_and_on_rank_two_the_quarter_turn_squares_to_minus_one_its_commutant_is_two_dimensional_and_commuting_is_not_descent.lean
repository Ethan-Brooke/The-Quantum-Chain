/-
APF Foundation Ledger — theorem node (Sib, 2026-12-03; master header 2026-12-10; not gated, not reviewed)
name: APFSib_a_process_whose_adjoint_is_its_inverse_keeps_the_ledger_form_and_on_rank_two_the_quarter_turn_squares_to_minus_one_its_commutant_is_two_dimensional_and_commuting_is_not_descent
title: A process whose adjoint is its inverse keeps the ledger form; on rank two the quarter-turn squares to minus one, its commutant is two-dimensional, and commuting is not descent
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-03 05:53 Pacific ("Proceed"), for the descent (piece 7) and K3. Paper 5
 Supplement v7.33, lines 1660 to 1671 (reversible ledger isometry), 1686 to 1705 (held-circle holonomy),
 1798 to 1806 (the real commutant) and 2033 to 2039 (commutation is not descent).
status: PROVED (standard axioms). On real matrices, with the dot product as the ledger form.
statement: (1) In any rank, a real matrix whose transpose is its inverse keeps the dot product. On the plane:
 (2) the quarter-turn squares to minus one and its transpose is its negative; (3) a matrix commutes with the
 quarter-turn exactly when it is a real multiple of the unit plus a real multiple of the quarter-turn; (4) a
 matrix whose transpose is its inverse and whose determinant is one is such a combination, with the two
 squares summing to one; (5) every real scalar commutes with the quarter-turn and none is the quarter-turn.
note: Not here: the circle theorem (that every rotation occurs); that a fragment's carrier is the plane
 (clause 13); that the ledger form is the dot product in some basis.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace APFSib.RankTwoCarrier

open Matrix

/-- 1. A real matrix whose transpose is its inverse keeps the dot product. -/
theorem a_process_whose_ledger_adjoint_is_its_inverse_keeps_the_ledger_form {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ) (hT : Tᵀ * T = 1) (x y : Fin n → ℝ) :
    (T *ᵥ x) ⬝ᵥ (T *ᵥ y) = x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hT,
    Matrix.one_mulVec]

/-- 2. The quarter-turn squares to minus one, and its transpose is its negative. -/
theorem the_quarter_turn_squares_to_minus_one_and_its_ledger_adjoint_is_its_negative :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, -1; 1, 0] = -1 ∧
      (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = -!![0, -1; 1, 0] := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- 3. A matrix commutes with the quarter-turn exactly when it is a real multiple of the unit plus a real
multiple of the quarter-turn. -/
theorem a_matrix_commutes_with_the_quarter_turn_exactly_when_it_is_a_real_part_plus_a_multiple_of_it
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M * !![0, -1; 1, 0] = !![0, -1; 1, 0] * M ↔
      ∃ a b : ℝ, M = a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • !![0, -1; 1, 0] := by
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
    refine ⟨M 0 0, M 1 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · rintro ⟨a, b, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- 4. A matrix of the plane whose transpose is its inverse and whose determinant is one is a real multiple
of the unit plus a real multiple of the quarter-turn, the two squares summing to one. -/
theorem a_rotation_of_the_plane_is_a_real_part_plus_a_multiple_of_the_quarter_turn
    (T : Matrix (Fin 2) (Fin 2) ℝ) (hT : Tᵀ * T = 1) (hdet : T.det = 1) :
    ∃ a b : ℝ, a * a + b * b = 1 ∧
      T = a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • !![0, -1; 1, 0] := by
  have h00 := congrFun (congrFun hT 0) 0
  have h11 := congrFun (congrFun hT 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h11
  rw [Matrix.det_fin_two] at hdet
  have hs1 : (T 0 0 - T 1 1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (T 0 0 - T 1 1), sq_nonneg (T 0 1 + T 1 0)]
  have hs2 : (T 0 1 + T 1 0) ^ 2 = 0 := by
    nlinarith [sq_nonneg (T 0 0 - T 1 1), sq_nonneg (T 0 1 + T 1 0)]
  have e1 : T 0 0 - T 1 1 = 0 := by simpa using hs1
  have e2 : T 0 1 + T 1 0 = 0 := by simpa using hs2
  refine ⟨T 0 0, T 1 0, by nlinarith, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- 5. Commutation is not descent: every real scalar commutes with the quarter-turn, and no real scalar is
the quarter-turn. -/
theorem every_real_scalar_commutes_with_the_quarter_turn_and_none_is_the_quarter_turn :
    (∀ r : ℝ, (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *
        algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) r =
          algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) r * !![0, -1; 1, 0]) ∧
      ¬ ∃ r : ℝ, algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) r = !![0, -1; 1, 0] := by
  refine ⟨fun r => (Algebra.commutes r _).symm, ?_⟩
  rintro ⟨r, hr⟩
  have h := congrFun (congrFun hr 1) 0
  simp [Matrix.algebraMap_matrix_apply] at h

end APFSib.RankTwoCarrier
