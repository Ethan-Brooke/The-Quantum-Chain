/-
APF Foundation Ledger — theorem node (session EthanBrooke-01WrrBvu, the builder, pass 599, 2026-12-12)
name: APFPaper5_K4_clause_27s_dichotomy_an_identification_of_two_places_tables_keeping_sums_products_and_real_multiples_sends_i_to_i_or_to_minus_i_so_is_complex_linear_or_conjugate_linear
title: An identification of one place's tables with another's that keeps sums, products and real multiples sends i to i or to minus i, so it is complex-linear or conjugate-linear
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib's MSG 256 section 3, item 1 ("every real *-isomorphism of the 2 x 2 complex tables is complex-linear or conjugate-linear", by hand); the builder's advice of 2026-12-11 23:52 on what is needed to derive clause 27, taken by the author at 23:56 ("proceed as advised").
consumes_inputs: none. Pure mathematics on 2 x 2 complex tables; no input, call or ruling is used.
statement: Let phi be any ring isomorphism of the 2 x 2 complex tables onto themselves that keeps real multiples
 (an R-algebra isomorphism).
 (the_image_of_i_is_central) phi sends the table i·1 into the centre.
 (the_image_of_i_is_i_or_minus_i) phi (i·1) is i·1 or (-i)·1.
 (complex_linear_when_i_goes_to_i) if phi (i·1) = i·1 then phi (c·T) = c·phi T for every complex c.
 (conjugate_linear_when_i_goes_to_minus_i) if phi (i·1) = (-i)·1 then phi (c·T) = conj c · phi T.
 (every_identification_is_complex_linear_or_conjugate_linear) so every such phi is one of the two.
 (both_kinds_occur) the identity sends i to i; the entrywise conjugate sends i to minus i.
reading: Clause 27 asks that two systems joined send i to the one quarter turn. For tables of this size, an
 identification of one place's tables with another's has one bit of freedom and no more: same hand, or mirror.
 What fixes the bit is not given here.
not_claimed: clause 27; that any joint, link or world fixes the bit; that a place's tables are all the 2 x 2
 complex tables; adjoints (not needed); the form W T W* (Skolem-Noether is not used); any K.
-/
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper5.K4.ClauseTwentySevenDichotomy

open Complex

theorem the_image_of_i_is_central
    (φ : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) :
    φ (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ Set.center (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Semigroup.mem_center_iff]
  intro g
  obtain ⟨h, rfl⟩ := φ.surjective g
  rw [← map_mul, ← map_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

theorem the_image_of_i_is_i_or_minus_i
    (φ : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) :
    φ (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∨
      φ (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (-I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hc := the_image_of_i_is_central φ
  rw [Matrix.center_eq_range] at hc
  obtain ⟨c, hcφ⟩ := hc
  have hsq : (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      ((-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, I_mul_I, ← Complex.coe_smul]
    norm_num
  have himg : φ (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * φ (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      ((-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [← map_mul, hsq, map_smul, map_one]
  rw [← hcφ] at himg
  have h00 := congrFun (congrFun himg 0) 0
  simp [Matrix.scalar_apply, Matrix.mul_apply, Matrix.diagonal_apply] at h00
  have hcc : c * c = I * I := by rw [I_mul_I]; linear_combination h00
  rcases mul_self_eq_mul_self_iff.mp hcc with h | h
  · left
    rw [← hcφ, h]
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  · right
    rw [← hcφ, h]
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]

theorem complex_linear_when_i_goes_to_i
    (φ : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (h : φ (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = I • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (c : ℂ) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    φ (c • T) = c • φ T := by
  have hsplit : ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
      c • S = (c.re : ℝ) • S + (c.im : ℝ) • ((I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * S) := by
    intro S
    rw [smul_mul_assoc, one_mul, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul]
    congr 1
    conv_lhs => rw [← Complex.re_add_im c]
  rw [hsplit T, map_add, map_smul, map_smul, map_mul, h, ← hsplit (φ T)]

theorem conjugate_linear_when_i_goes_to_minus_i
    (φ : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (h : φ (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (-I) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (c : ℂ) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    φ (c • T) = (starRingEnd ℂ c) • φ T := by
  have hsplit : c • T = (c.re : ℝ) • T + (c.im : ℝ) • ((I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * T) := by
    rw [smul_mul_assoc, one_mul, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul]
    congr 1
    conv_lhs => rw [← Complex.re_add_im c]
  have hconj : (starRingEnd ℂ c) • φ T =
      (c.re : ℝ) • φ T + (c.im : ℝ) • (((-I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * φ T) := by
    rw [smul_mul_assoc, one_mul, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul]
    congr 1
    apply Complex.ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul, map_mul, h, hconj]

theorem every_identification_is_complex_linear_or_conjugate_linear
    (φ : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ (c : ℂ) (T : Matrix (Fin 2) (Fin 2) ℂ), φ (c • T) = c • φ T) ∨
      (∀ (c : ℂ) (T : Matrix (Fin 2) (Fin 2) ℂ), φ (c • T) = (starRingEnd ℂ c) • φ T) := by
  rcases the_image_of_i_is_i_or_minus_i φ with h | h
  · exact Or.inl (complex_linear_when_i_goes_to_i φ h)
  · exact Or.inr (conjugate_linear_when_i_goes_to_minus_i φ h)

theorem both_kinds_occur :
    (∃ φ : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
      φ (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (∃ φ : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
      φ (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (-I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  refine ⟨⟨AlgEquiv.refl, rfl⟩, ⟨Complex.conjAe.mapMatrix, ?_⟩⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end APFPaper5.K4.ClauseTwentySevenDichotomy
