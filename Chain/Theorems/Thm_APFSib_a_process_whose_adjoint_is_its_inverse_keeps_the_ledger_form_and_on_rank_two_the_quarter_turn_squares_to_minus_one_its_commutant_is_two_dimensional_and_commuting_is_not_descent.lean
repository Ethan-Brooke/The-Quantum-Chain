/-
APFSib.RankTwoCarrier. Draft, not gated, not reviewed. Sib, session EthanBrooke-01WrrBvt, 2026-12-03.

On whose word: the author, 05:53 Pacific, "Proceed", to this seat's line: "the descent (piece 7 on the map,
short algebra), and read K3 the way I read K2."

Source: Paper 5 Supplement v7.33.
- Lines 1660 to 1671, "Reversible ledger isometry": a represented coherent loop whose ledger adjoint is its
  inverse keeps the ledger form.
- Lines 1686 to 1705, "Effective local Held-circle holonomy": the quarter-turn squares to minus the
  identity and its ledger adjoint is its negative.
- Lines 1798 to 1806: "the full real commutant" of the quarter-turn.
- Lines 2033 to 2039, "Commutation is not descent": the real scalars commute with the quarter-turn on the
  plane but do not contain it.

What is here, with the dot product as the ledger form.
1. In any rank: a real matrix whose transpose is its inverse keeps the dot product.
2. On the plane: the quarter-turn squares to minus one, and its transpose is its negative.
3. On the plane: a matrix commutes with the quarter-turn exactly when it is a real multiple of the unit
   plus a real multiple of the quarter-turn.
4. On the plane: a matrix whose transpose is its inverse and whose determinant is one is such a
   combination, with the two squares summing to one. So it commutes with the quarter-turn.
5. On the plane: every real scalar commutes with the quarter-turn, and no real scalar is the quarter-turn.
   So the descent cannot do without the J-module closure.

What is not here. The circle theorem itself: that the image of the coherent loops is the whole rotation
group. The Supplement gets that from connectedness, faithfulness and a Lie condition, with a named import.
4 says only what each rotation is, not that every rotation occurs. That a fragment's carrier is the plane:
that is clause 13. That the ledger form on the carrier is the dot product in some basis.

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
