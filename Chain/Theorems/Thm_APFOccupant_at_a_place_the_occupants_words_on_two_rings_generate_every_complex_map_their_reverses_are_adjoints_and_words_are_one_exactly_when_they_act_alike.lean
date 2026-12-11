/-
APF Foundation Ledger — theorem node DRAFT (Sib, side pass 13, 2026-12-09; carried into the master tree by the builder,
 2026-12-09 18:45; not gated, not reviewed). The code below this header is hers.
name: APFOccupant_at_a_place_the_occupants_words_on_two_rings_generate_every_complex_map_their_reverses_are_adjoints_and_words_are_one_exactly_when_they_act_alike
title: At a place, the occupant's words on two rings generate every complex map; their reverses are adjoints; and
 words are one exactly when they act alike
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's side pass 13 (package sha256 a5fca917e5e538532ed9024430ebfe81e028b499d2a63033d095f3133c85a28e; theorem file sha256 f05864412f0c3c13d26cd43a7244289b2cb5d7ed2d01fe92ef17caf41c55dc0d). Carried on the author
 to this seat, 2026-12-09 18:39 Pacific: "proceed", after this seat named Sib's side passes 13 and 14 as next here.
status: PROVED (standard axioms).
statement: in words (Sib's). 1. Each word acts on the number as its matrix acts on the number read in the complex
 numbers. 2. Each word's reverse is its adjoint: K K* = 1 for the three words. 3. The real algebra the three words
 generate is all of Matrix (Fin 2) (Fin 2) C. 4. A readout that is the number itself (call 8) tells two complex
 matrices apart exactly when they differ on some number of whole Gaussian numbers.
note: Sib's note: clauses 4 to 6 of Paper 5 at one place on the occupant's own words; not the K2 end. The heading turn
 is record 144's sentence, not on the BASIS 44 list: an end that used it would add one item unless it is derived.
 Carried: the code is hers, unchanged but for its definitions (moved to Def_APFOccupant_OnTwoRingsThePlacesNumberReadInTheComplexNumbersTheMatricesOfKnockingRing0KnockingRing1AndTurningTheHeadingsAndTheRealAlgebraTheyGenerate)
 and two linter options set, so that her proofs build without warnings.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_OnTwoRingsThePlacesNumberReadInTheComplexNumbersTheMatricesOfKnockingRing0KnockingRing1AndTurningTheHeadingsAndTheRealAlgebraTheyGenerate
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace APFOccupant.Readout

open Matrix Complex

open Matrix Complex



lemma iG_coe : ((⟨0, 1⟩ : GaussianInt) : ℂ) = I := by
  apply Complex.ext <;> simp [GaussianInt.toComplex_def]

/-- **1. Each word acts on the number as its matrix.** -/
theorem knock0_acts (u v : GaussianInt) :
    K0 *ᵥ toC u v = toC (⟨0, 1⟩ * u) v := by
  ext j; fin_cases j <;> simp [K0, toC, mulVec, dotProduct, Fin.sum_univ_two, iG_coe]

theorem knock1_acts (u v : GaussianInt) :
    K1 *ᵥ toC u v = toC u (⟨0, 1⟩ * v) := by
  ext j; fin_cases j <;> simp [K1, toC, mulVec, dotProduct, Fin.sum_univ_two, iG_coe]

theorem turn_acts (u v : GaussianInt) :
    T *ᵥ toC u v = toC (-v) u := by
  ext j; fin_cases j <;> simp [T, toC, mulVec, dotProduct, Fin.sum_univ_two]

/-- **2. Each word's reverse is its adjoint.** -/
theorem K0_unitary : K0 * K0ᴴ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [K0, conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]

theorem K1_unitary : K1 * K1ᴴ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [K1, conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]

theorem T_unitary : T * Tᴴ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [T, conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]


lemma K0_mem : K0 ∈ Gen := Algebra.subset_adjoin (by simp)
lemma K1_mem : K1 ∈ Gen := Algebra.subset_adjoin (by simp)
lemma T_mem : T ∈ Gen := Algebra.subset_adjoin (by simp)

/-- The common knock is the scalar i. -/
lemma knockAll_eq : K0 * K1 = (I : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [K0, K1, Matrix.mul_apply, Fin.sum_univ_two]

/-- The four matrix units, from Z = K0 K0 and T. -/
lemma E00_eq : (1/2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - K0 * K0) = !![1, 0; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [K0, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma E11_eq : (1/2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + K0 * K0) = !![0, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [K0, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma E10_eq : (1/2 : ℝ) • (T + K0 * K0 * T) = !![0, 0; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [K0, T, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma E01_eq : (1/2 : ℝ) • (K0 * K0 * T - T) = !![0, 1; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [K0, T, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma E00_mem : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ Gen := by
  rw [← E00_eq]
  exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (Subalgebra.one_mem _)
    (Subalgebra.mul_mem _ K0_mem K0_mem)) _

lemma E11_mem : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) ∈ Gen := by
  rw [← E11_eq]
  exact Subalgebra.smul_mem _ (Subalgebra.add_mem _ (Subalgebra.one_mem _)
    (Subalgebra.mul_mem _ K0_mem K0_mem)) _

lemma E10_mem : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ Gen := by
  rw [← E10_eq]
  exact Subalgebra.smul_mem _ (Subalgebra.add_mem _ T_mem
    (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ K0_mem K0_mem) T_mem)) _

lemma E01_mem : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ Gen := by
  rw [← E01_eq]
  exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _
    (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ K0_mem K0_mem) T_mem) T_mem) _

lemma iI_mem : ((I : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ Gen := by
  rw [← knockAll_eq]; exact Subalgebra.mul_mem _ K0_mem K1_mem

/-- A complex multiple of a member is a member: c • M = re c • M + im c • (i M). -/
lemma csmul_mem (c : ℂ) {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M ∈ Gen) : c • M ∈ Gen := by
  have h : c • M = (c.re : ℝ) • M + (c.im : ℝ) • (((I : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * M) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_mul, Matrix.one_mul, smul_eq_mul]
    rw [show ((c.re : ℝ) • M i j) = (c.re : ℂ) * M i j from rfl,
        show ((c.im : ℝ) • (I * M i j)) = (c.im : ℂ) * (I * M i j) from rfl]
    conv_lhs => rw [← Complex.re_add_im c]
    ring
  rw [h]
  exact Subalgebra.add_mem _ (Subalgebra.smul_mem _ hM _)
    (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ iI_mem hM) _)

/-- **3. The real algebra the three words generate is every complex 2x2 matrix.** -/
theorem the_words_generate_every_complex_map : Gen = ⊤ := by
  rw [eq_top_iff]
  intro M _
  have hM : M = M 0 0 • !![1, 0; 0, 0] + M 0 1 • !![0, 1; 0, 0]
      + M 1 0 • !![0, 0; 1, 0] + M 1 1 • !![0, 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hM]
  exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.add_mem _
    (csmul_mem _ E00_mem) (csmul_mem _ E01_mem)) (csmul_mem _ E10_mem)) (csmul_mem _ E11_mem)

/-- **4. Two complex matrices act alike on every number of whole Gaussian numbers exactly when they are equal.**
So under a readout that is the number itself, words are one exactly when their matrices agree. -/
theorem act_alike_iff_equal (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ u v : GaussianInt, A *ᵥ toC u v = B *ᵥ toC u v) ↔ A = B := by
  constructor
  · intro h
    have h1 := h 1 0
    have h2 := h 0 1
    ext i j
    fin_cases j
    · have := congrFun h1 i
      fin_cases i <;> simpa [toC, mulVec, dotProduct, Fin.sum_univ_two] using this
    · have := congrFun h2 i
      fin_cases i <;> simpa [toC, mulVec, dotProduct, Fin.sum_univ_two] using this
  · rintro rfl _ _; rfl

end APFOccupant.Readout
