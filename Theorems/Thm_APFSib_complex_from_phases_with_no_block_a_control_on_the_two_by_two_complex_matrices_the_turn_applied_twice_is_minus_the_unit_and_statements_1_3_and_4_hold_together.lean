/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_complex_from_phases_with_no_block_a_control_on_the_two_by_two_complex_matrices_the_turn_applied_twice_is_minus_the_unit_and_statements_1_3_and_4_hold_together
title: Complex from phases with no block, a control: on the two by two complex matrices the turn applied twice is minus the unit, and statements 1, 3 and 4 hold together
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
restated: 2026-12-04, HEADER ONLY, at the builder's report (MSG_builder_051) that the gate refused the header. The name
 line is set to the file's own name, and lines the header lacked are added. No declaration is changed: every
 line from the end of this comment on is the file as it was (sha256 of the file before: bd87b55fea6e018cb7e3d0dc79759895e0aebe2ddaa1e13ee99c5fc6d799eaa1).
source: CONSULTED FIRST. The files imported below, and the author's word named in the page of 2026-12-03 that carries this file.
status: A control on the complex two by two matrices. Nothing here is a world. It shows that the hypotheses
 of the no-block theorems can hold together, with record weights for readings.
statement: in words. On the complex two by two matrices, with the adjoint the conjugate transpose. Readings:
 the four record weights of the earlier controls. Effects: every self-adjoint matrix. Turn: i times the
 unit. Arms: the two diagonal units. Then hypotheses a to e of the revised theorem hold, statement 3 holds,
 the turn applied twice is minus the unit, and statement 4 holds: no reading of an effect changes when the
 one-arm turn applied four times is applied on both sides.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_complex_from_phases_with_no_block_a_quarter_turn_makes_the_generated_algebra_complex_outright_and_four_times_unseen_gives_an_ideal_where_the_turn_twice_is_minus_one
import Theorems.Thm_APFSib_complex_from_phases_revised_a_control_on_the_two_by_two_complex_matrices_four_record_weights_meet_every_hypothesis_and_the_generated_algebra_is_all_of_it

set_option autoImplicit false

namespace APFSib.ComplexFromPhasesNoBlockControl

/-- On the two by two complex matrices the hypotheses of the no-block theorems hold together. -/
theorem on_the_two_by_two_complex_matrices_the_hypotheses_of_the_no_block_theorems_hold_together :
    ∃ (Ω : Set (Matrix (Fin 2) (Fin 2) ℂ → ℝ)) (Eff : Set (Matrix (Fin 2) (Fin 2) ℂ))
      (u q₁ q₂ : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ e ∈ Eff, star e = e) ∧
      (∀ a b : Matrix (Fin 2) (Fin 2) ℂ, star a = a → star b = b → (∀ ω ∈ Ω, ω a = ω b) → a = b) ∧
      q₁ ∈ Eff ∧ q₂ ∈ Eff ∧ q₁ + q₂ = 1 ∧ q₁ * q₂ = 0 ∧ q₂ * q₁ = 0 ∧
      star u * u = 1 ∧ u * star u = 1 ∧
      (∀ ω ∈ Ω, ∀ e ∈ Eff, ω (star u * e * u) = ω e) ∧
      (∃ ω ∈ Ω, ∃ e ∈ Eff,
        ω (star ((u * q₁ + q₂) * (u * q₁ + q₂)) * e * ((u * q₁ + q₂) * (u * q₁ + q₂))) ≠ ω e) ∧
      u * u = -1 ∧
      (∀ ω ∈ Ω, ∀ e ∈ Eff,
        ω (star ((u * q₁ + q₂) * (u * q₁ + q₂) * ((u * q₁ + q₂) * (u * q₁ + q₂))) * e *
          ((u * q₁ + q₂) * (u * q₁ + q₂) * ((u * q₁ + q₂) * (u * q₁ + q₂)))) = ω e) := by
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Set (Matrix (Fin 2) (Fin 2) ℂ → ℝ),
      Ω = {fun a => (a 0 0).re, fun a => (a 1 1).re, fun a => (a 0 0 + a 0 1 + a 1 0 + a 1 1).re,
        fun a => (a 0 0 + Complex.I * a 0 1 - Complex.I * a 1 0 + a 1 1).re} := ⟨_, rfl⟩
  have m0 : (fun a : Matrix (Fin 2) (Fin 2) ℂ => (a 0 0).re) ∈ Ω := by
    rw [hΩ]; exact Or.inl rfl
  have m1 : (fun a : Matrix (Fin 2) (Fin 2) ℂ => (a 1 1).re) ∈ Ω := by
    rw [hΩ]; exact Or.inr (Or.inl rfl)
  have m2 : (fun a : Matrix (Fin 2) (Fin 2) ℂ => (a 0 0 + a 0 1 + a 1 0 + a 1 1).re) ∈ Ω := by
    rw [hΩ]; exact Or.inr (Or.inr (Or.inl rfl))
  have m3 : (fun a : Matrix (Fin 2) (Fin 2) ℂ =>
      (a 0 0 + Complex.I * a 0 1 - Complex.I * a 1 0 + a 1 1).re) ∈ Ω := by
    rw [hΩ]; exact Or.inr (Or.inr (Or.inr rfl))
  have key : ∀ a : Matrix (Fin 2) (Fin 2) ℂ, star a = a →
      (a 0 0).im = 0 ∧ (a 1 1).im = 0 ∧ (a 1 0).re = (a 0 1).re ∧ (a 1 0).im = -(a 0 1).im := by
    intro a ha
    have h00 := congrArg Complex.im (congrFun (congrFun ha 0) 0)
    have h11 := congrArg Complex.im (congrFun (congrFun ha 1) 1)
    have h01r := congrArg Complex.re (congrFun (congrFun ha 0) 1)
    have h01i := congrArg Complex.im (congrFun (congrFun ha 0) 1)
    simp [Matrix.star_apply] at h00 h11 h01r h01i
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hsep : ∀ a b : Matrix (Fin 2) (Fin 2) ℂ, star a = a → star b = b →
      (∀ ω ∈ Ω, ω a = ω b) → a = b := by
    intro a b ha hb h
    obtain ⟨a00, a11, a10r, a10i⟩ := key a ha
    obtain ⟨b00, b11, b10r, b10i⟩ := key b hb
    have h0 : (a 0 0).re = (b 0 0).re := h _ m0
    have h1 : (a 1 1).re = (b 1 1).re := h _ m1
    have h2 : (a 0 0 + a 0 1 + a 1 0 + a 1 1).re = (b 0 0 + b 0 1 + b 1 0 + b 1 1).re := h _ m2
    have h3 : (a 0 0 + Complex.I * a 0 1 - Complex.I * a 1 0 + a 1 1).re =
        (b 0 0 + Complex.I * b 0 1 - Complex.I * b 1 0 + b 1 1).re := h _ m3
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, zero_sub] at h2 h3
    have e00 : a 0 0 = b 0 0 := Complex.ext h0 (by rw [a00, b00])
    have e11 : a 1 1 = b 1 1 := Complex.ext h1 (by rw [a11, b11])
    have e01 : a 0 1 = b 0 1 := Complex.ext (by linarith) (by linarith)
    have e10 : a 1 0 = b 1 0 := Complex.ext (by linarith [congrArg Complex.re e01])
      (by linarith [congrArg Complex.im e01])
    ext i j
    fin_cases i <;> fin_cases j <;> first | exact e00 | exact e01 | exact e10 | exact e11
  have hstarI : star (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = -(Complex.I • 1) := by
    rw [star_smul, star_one]
    simp
  have hconj : ∀ e : Matrix (Fin 2) (Fin 2) ℂ,
      star (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * e * (Complex.I • 1) = e := by
    intro e
    rw [hstarI, neg_mul, neg_mul, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul,
      Complex.I_mul_I, neg_one_smul, neg_neg]
  have hq1 : star (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) = Matrix.single 0 0 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, Matrix.single]
  have hq2 : star (Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ)) = Matrix.single 1 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, Matrix.single]
  have hQ : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) + Matrix.single 1 1 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.single]
  have hx : star (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) + Matrix.single 1 0 1) =
      Matrix.single 0 1 1 + Matrix.single 1 0 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, Matrix.single]
  have h12 : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) * Matrix.single 1 1 1 = 0 := by simp
  have h21 : Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) * Matrix.single 0 0 1 = 0 := by simp
  have hJ : Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) * Complex.I • 1 = -1 := by
    rw [smul_mul_smul_comm, one_mul, Complex.I_mul_I, neg_one_smul]
  have hc : ∀ q : Matrix (Fin 2) (Fin 2) ℂ,
      Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) * q = q * Complex.I • 1 := by
    intro q
    rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  have hfour := APFSib.ComplexFromPhasesNoBlock.where_the_turn_applied_four_times_is_the_unit_so_is_the_one_arm_turn_applied_four_times
    (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (Matrix.single 0 0 1) (Matrix.single 1 1 1)
    (hc _) (hc _) hQ h12 h21 (by rw [hJ, neg_mul_neg, one_mul])
  refine ⟨Ω, {e | star e = e}, Complex.I • 1, Matrix.single 0 0 1, Matrix.single 1 1 1,
    fun e he => he, hsep, hq1, hq2, hQ, h12, h21, ?_, ?_, ?_, ?_, hJ, ?_⟩
  · rw [hstarI, neg_mul, smul_mul_smul_comm, one_mul, Complex.I_mul_I, neg_one_smul, neg_neg]
  · rw [hstarI, mul_neg, smul_mul_smul_comm, one_mul, Complex.I_mul_I, neg_one_smul, neg_neg]
  · intro ω _ e _
    rw [hconj e]
  · refine ⟨_, m2, Matrix.single 0 1 1 + Matrix.single 1 0 1, hx, ?_⟩
    simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.single]
    norm_num
  · intro ω _ e _
    rw [hfour, star_one, one_mul, mul_one]

end APFSib.ComplexFromPhasesNoBlockControl
