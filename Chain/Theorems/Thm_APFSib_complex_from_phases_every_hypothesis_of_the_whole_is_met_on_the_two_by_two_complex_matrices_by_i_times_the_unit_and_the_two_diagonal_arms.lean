/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_complex_from_phases_every_hypothesis_of_the_whole_is_met_on_the_two_by_two_complex_matrices_by_i_times_the_unit_and_the_two_diagonal_arms
title: Complex from phases, a control: every hypothesis of the whole is met on the two by two complex matrices, by i times the unit and the two diagonal arms
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
restated: 2026-12-04, HEADER ONLY, at the builder's report (MSG_builder_051) that the gate refused the header. The name
 line is set to the file's own name, and lines the header lacked are added. No declaration is changed: every
 line from the end of this comment on is the file as it was (sha256 of the file before: 92671b317e24cb417d97c01ca377c778b3ecccaf647289cd59c7605d994f6000).
source: CONSULTED FIRST. The files imported below, and the author's word named in the page of 2026-12-03 that carries this file.
status: A control on the complex two by two matrices. Nothing here is a world. It shows that the hypotheses of
 the theorem of this morning can hold together. Every element is taken as an effect, which no fragment does;
 the control is of the algebra, not of a fragment.
statement: in words. On the complex two by two matrices, with the adjoint the conjugate transpose: take as
 readings the real and imaginary parts of the entries, as effects every element, as the turn i times the unit,
 and as the arms the two diagonal units. Then the readings tell every two elements apart; the effects generate;
 the algebra is one block; a real multiple of the unit that is an adjoint times its element is at least nought;
 no element but nought has its adjoint times itself nought; the turn's adjoint is its inverse on both sides;
 the arms are idempotent, annihilate each other and add up to the unit; no reading of any element changes when
 the turn is applied on both sides; and the reading of the real part of the upper right entry changes when the
 one-arm turn applied twice is applied on both sides of the upper right unit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_complex_from_phases_a_turn_no_record_sees_on_the_whole_that_a_record_sees_applied_twice_to_one_arm_makes_a_one_block_real_algebra_with_an_adjoint_complex
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order

set_option autoImplicit false

namespace APFSib.ComplexFromPhasesControl

open scoped ComplexOrder

/-- Every hypothesis of the whole is met on the two by two complex matrices. -/
theorem every_hypothesis_of_the_whole_is_met_on_the_two_by_two_complex_matrices :
    ∃ (Ω : Set (Matrix (Fin 2) (Fin 2) ℂ → ℝ)) (Eff : Set (Matrix (Fin 2) (Fin 2) ℂ))
      (u q₁ q₂ : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ a b : Matrix (Fin 2) (Fin 2) ℂ, (∀ ω ∈ Ω, ω a = ω b) → a = b) ∧
      Algebra.adjoin ℝ Eff = ⊤ ∧
      (∀ z : Matrix (Fin 2) (Fin 2) ℂ, star z = z → (∀ a : Matrix (Fin 2) (Fin 2) ℂ, z * a = a * z) →
        ∃ r : ℝ, z = r • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      (∀ (x : Matrix (Fin 2) (Fin 2) ℂ) (r : ℝ),
        star x * x = r • (1 : Matrix (Fin 2) (Fin 2) ℂ) → 0 ≤ r) ∧
      (∀ x : Matrix (Fin 2) (Fin 2) ℂ, star x * x = 0 → x = 0) ∧
      star u * u = 1 ∧ u * star u = 1 ∧
      q₁ + q₂ = 1 ∧ q₁ * q₁ = q₁ ∧ q₂ * q₂ = q₂ ∧ q₁ * q₂ = 0 ∧ q₂ * q₁ = 0 ∧
      (∀ ω ∈ Ω, ∀ e ∈ Eff, ω (star u * e * u) = ω e) ∧
      (∃ ω ∈ Ω, ∃ e : Matrix (Fin 2) (Fin 2) ℂ,
        ω (star ((u * q₁ + q₂) * (u * q₁ + q₂)) * e * ((u * q₁ + q₂) * (u * q₁ + q₂))) ≠ ω e) := by
  refine ⟨{ω | ∃ i j, ω = fun a => (a i j).re} ∪ {ω | ∃ i j, ω = fun a => (a i j).im}, Set.univ,
    Complex.I • 1, Matrix.single 0 0 1, Matrix.single 1 1 1, ?_, Algebra.adjoin_univ ℝ _, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h
    ext i j
    apply Complex.ext
    · exact h _ (Or.inl ⟨i, j, rfl⟩)
    · exact h _ (Or.inr ⟨i, j, rfl⟩)
  · intro z hz hcz
    have hs : z ∈ Set.range (Matrix.scalar (Fin 2)) :=
      Matrix.mem_range_scalar_of_commute_single fun i i' _ => (hcz (Matrix.single i i' 1)).symm
    obtain ⟨c, rfl⟩ := hs
    have h00 := congrFun (congrFun hz 0) 0
    have him : c.im = 0 := by
      have h' := congrArg Complex.im h00
      simp [Matrix.star_apply] at h'
      linarith
    refine ⟨c.re, ?_⟩
    ext i j
    by_cases h : i = j
    · subst h
      simp [Complex.ext_iff, him]
    · simp [h]
  · intro x r h
    have h00 := congrFun (congrFun h 0) 0
    have h' := congrArg Complex.re h00
    simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Complex.mul_re] at h'
    nlinarith [mul_self_nonneg (x 0 0).re, mul_self_nonneg (x 0 0).im, mul_self_nonneg (x 1 0).re,
      mul_self_nonneg (x 1 0).im]
  · intro x h
    rw [Matrix.star_eq_conjTranspose] at h
    exact Matrix.conjTranspose_mul_self_eq_zero.mp h
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.single]
  · simp
  · simp
  · simp
  · simp
  · intro ω _ e _
    have h : star (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * e * (Complex.I • 1) = e := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]
    rw [h]
  · refine ⟨fun a => (a 0 1).re, Or.inl ⟨0, 1, rfl⟩, Matrix.single 0 1 1, ?_⟩
    simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.single]
    norm_num

end APFSib.ComplexFromPhasesControl
