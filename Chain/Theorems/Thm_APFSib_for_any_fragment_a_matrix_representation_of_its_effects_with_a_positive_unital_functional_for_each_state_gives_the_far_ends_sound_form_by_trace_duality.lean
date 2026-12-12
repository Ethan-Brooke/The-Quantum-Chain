/-
APF Foundation Ledger — theorem node (Sib, 2026-12-02; master header 2026-12-10; not gated, not reviewed)
name: APFSib_for_any_fragment_a_matrix_representation_of_its_effects_with_a_positive_unital_functional_for_each_state_gives_the_far_ends_sound_form_by_trace_duality
title: For any fragment, a matrix representation of its effects with a positive unital functional for each state gives the far end's sound form by trace duality
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-02 22:27 Pacific ("proceed"), to type Paper 5's soundness statement for
 any fragment. Paper 5 Supplement v7.33, "Ledger-complete finite-fragment quantum soundness", its last step
 by "Physical-state density extension" (finite trace duality).
status: PROVED (standard axioms). For any fragment, on one carrier of rank n. The last step of that theorem,
 not the theorem.
statement: (1) A linear functional on the complex matrices of rank n is the trace against its matrix. (2) The
 matrix with entries v a times the conjugate of v b is positive. (3) If a fragment's effects are positive
 contraction matrices of rank n, each measurement's effects sum to one, and each state has a linear
 functional on all the matrices that respects the conjugate transpose, has real part at least nought on
 positive matrices, takes the unit to one and gives the fragment's weight on each effect, then the fragment
 has the far end's sound form, items (i) to (iv), each state's density matrix being its functional's.
note: None of the 32 clauses is a hypothesis. One block, not a sum of blocks. The functional is asked on all
 the matrices; its extension from the effects' span is the companion state-extension theorem. Items (v) and
 (vi) are not touched. Nothing here says a weight is a probability.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheMatrixOfALinearFunctionalOnMatricesReadOffItsValuesOnTheMatrixUnits
import Definitions.Def_APFTarget_TheFarEndPaper5sSoundFragmentAndItsFourSaturationConditionsAsNamedFurtherKs
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Complex.BigOperators

set_option autoImplicit false

namespace APFSib.TraceDualityThm

open APFTarget APFSib.TraceDuality

variable {n : ℕ}

/-- The trace of a product of two matrices, as a sum over both indices. -/
theorem the_trace_of_a_product_as_a_double_sum (M R : Matrix (Fin n) (Fin n) ℂ) :
    tr (M * R) = ∑ i, ∑ j, M i j * R j i := by
  show (∑ i, (M * R) i i) = _
  simp only [Matrix.mul_apply]

/-- 1. A linear functional on the matrices of rank `n` is the trace against its matrix. -/
theorem a_functional_on_matrices_is_the_trace_against_its_matrix
    (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    φ A = tr (dualOf φ * A) := by
  have h0 : φ A = φ (∑ i, ∑ j, Matrix.single i j (A i j)) :=
    congrArg φ (Matrix.matrix_eq_sum_single A)
  have h1 : φ A = ∑ i, ∑ j, A i j * φ (Matrix.single i j 1) := by
    rw [h0]
    simp only [map_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    have hs : Matrix.single i j (A i j) = (A i j) • Matrix.single i j (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, smul_eq_mul]
  rw [h1]
  show _ = ∑ i, (dualOf φ * A) i i
  simp only [Matrix.mul_apply, dualOf]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

/-- 2. The matrix with entries `v a` times the conjugate of `v b` is positive. -/
theorem the_matrix_of_a_vector_against_its_conjugate_is_positive (v : Fin n → ℂ) :
    Pos (fun a b => v a * star (v b) : Matrix (Fin n) (Fin n) ℂ) := by
  refine ⟨fun i j => ?_, fun w => ?_⟩
  · show v j * star (v i) = star (v i * star (v j))
    rw [star_mul', star_star, mul_comm]
  · have hfac : (∑ i, ∑ j, star (w i) * (v i * star (v j)) * w j) =
        (∑ i, star (w i) * v i) * star (∑ i, star (w i) * v i) := by
      rw [star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [star_mul', star_star]
      ring
    show 0 ≤ (∑ i, ∑ j, star (w i) * (v i * star (v j)) * w j).re
    rw [hfac, Complex.star_def, Complex.mul_conj]
    exact_mod_cast Complex.normSq_nonneg _

/-- The conjugate transpose of the matrix unit at `j`, `i` is the matrix unit at `i`, `j`. -/
theorem the_conjugate_transpose_of_a_matrix_unit (i j : Fin n) :
    ct (Matrix.single j i (1 : ℂ)) = Matrix.single i j (1 : ℂ) := by
  funext a b
  show star (Matrix.single j i (1 : ℂ) b a) = Matrix.single i j (1 : ℂ) a b
  by_cases h : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · have h' : ¬ (j = b ∧ i = a) := fun hh => h ⟨hh.2, hh.1⟩
    simp [h, h']

/-- 3. THE STEP. For any fragment: effects given as positive contractions of rank `n`, measurements
summing to one, and for each state a linear functional on all the matrices of rank `n` that respects the
conjugate transpose, has a real part at least nought on every positive matrix, takes the unit to one and
gives the fragment's weight on each effect. Then the fragment has the far end's sound form. -/
theorem for_any_fragment_effects_and_positive_unital_functionals_give_the_far_ends_sound_form
    (F : Fragment) (n : ℕ) (e : F.Ef → Matrix (Fin n) (Fin n) ℂ)
    (ω : F.St → (Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ))
    (heff : ∀ x, PosContraction (e x))
    (hmeas : ∀ m, (@Finset.univ (F.Out m) (F.outFin m)).sum (fun o => e (F.effectOf m o)) = 1)
    (hadj : ∀ s A, ω s (ct A) = star (ω s A))
    (hpos : ∀ s A, Pos A → 0 ≤ (ω s A).re)
    (hunit : ∀ s, ω s 1 = 1)
    (hweight : ∀ s x, F.weight s x = (ω s (e x)).re) :
    SoundTarget F := by
  refine ⟨{ n := n, ρ := fun s => dualOf (ω s), e := e, effects_pos := heff,
            states_density := fun s => ⟨⟨fun i j => ?_, fun v => ?_⟩, ?_⟩,
            meas_sum := hmeas, weight_trace := fun s x => ?_ }⟩
  · show ω s (Matrix.single i j 1) = star (ω s (Matrix.single j i 1))
    rw [← hadj, the_conjugate_transpose_of_a_matrix_unit]
  · have hT := a_functional_on_matrices_is_the_trace_against_its_matrix (ω s)
      (fun a b => v a * star (v b) : Matrix (Fin n) (Fin n) ℂ)
    have hq : (∑ i, ∑ j, star (v i) * dualOf (ω s) i j * v j) =
        ω s (fun a b => v a * star (v b) : Matrix (Fin n) (Fin n) ℂ) := by
      refine ((hT.trans (the_trace_of_a_product_as_a_double_sum _ _)).trans ?_).symm
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      show dualOf (ω s) i j * (v j * star (v i)) = star (v i) * dualOf (ω s) i j * v j
      ring
    show 0 ≤ (∑ i, ∑ j, star (v i) * dualOf (ω s) i j * v j).re
    rw [hq]
    exact hpos s _ (the_matrix_of_a_vector_against_its_conjugate_is_positive v)
  · have h1 := a_functional_on_matrices_is_the_trace_against_its_matrix (ω s) 1
    rw [Matrix.mul_one, hunit] at h1
    exact h1.symm
  · rw [hweight]
    exact congrArg Complex.re (a_functional_on_matrices_is_the_trace_against_its_matrix (ω s) (e x))

end APFSib.TraceDualityThm
