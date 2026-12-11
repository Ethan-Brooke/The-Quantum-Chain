/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-03; not gated, not reviewed,
 not released)
name: APFTarget_the_complex_sound_form_gives_the_sound_form_and_makes_the_readout_algebra_complex_it_has_a_central_element_whose_square_is_minus_one
title: The complex sound form gives the sound form, and makes the readout algebra complex: it has a central element whose square is minus one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. ComplexReadoutRep and ComplexSoundTarget (Def_APFTarget_TheFarEndsComplexSoundForm...,
 this date), SoundTarget (Def_APFTarget_TheFarEndPaper5sSoundFragment...). Record 100, call C (b) of Sib's TEE_UP of
 2026-12-03 06:29. Sib's descent of 06:04 and its reading backwards of 06:29, which this file does not import.
status: Every statement is about SUPPLIED data: a fragment and a real algebra A. Nothing here says any fragment
 meets either form.
statement: in words.
 1. A fragment that meets the complex sound form with readout algebra A meets the sound form.
 2. If the readout algebra A is represented faithfully, with its image closed under multiplication by i, then A
    has an element j that commutes with every element of A and whose square is minus one; j is represented by
    i times the unit.
 3. So the complex sound form makes A a complex algebra, in the sense of Sib's file of 06:04.
note: Statement 2 is the descent of 06:04 at the case where the quarter-turn is i times the unit, proved here
 directly. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFTarget_TheFarEndsComplexSoundFormTheReadoutAlgebraRepresentedFaithfullyWithEveryEffectInItsImageAndItsImageClosedUnderMultiplicationByI

set_option autoImplicit false

namespace APFTarget.ComplexForm

variable {F : Fragment} {A : Type} [Ring A] [Algebra ℝ A]

/-- 1. The complex sound form gives the sound form. -/
theorem soundTarget_of_complexSoundTarget (h : ComplexSoundTarget F A) : SoundTarget F := by
  obtain ⟨Q⟩ := h
  exact ⟨Q.R⟩

/-- 2. The readout algebra has an element, represented by `i` times the unit, that commutes with every
element and whose square is minus one. -/
theorem the_readout_algebra_has_a_central_element_whose_square_is_minus_one
    (Q : ComplexReadoutRep F A) :
    ∃ j : A, Q.π j = Complex.I • (1 : Matrix (Fin Q.R.n) (Fin Q.R.n) ℂ) ∧
      (∀ a : A, j * a = a * j) ∧ j * j = -1 := by
  obtain ⟨j, hj⟩ := Q.image_closed_under_i 1
  rw [map_one] at hj
  refine ⟨j, hj, fun a => Q.faithful ?_, Q.faithful ?_⟩
  · rw [map_mul, map_mul, hj, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  · rw [map_mul, hj, map_neg, map_one, smul_mul_assoc, one_mul, smul_smul, Complex.I_mul_I,
      neg_one_smul]

/-- 3. The complex sound form makes the readout algebra complex. -/
theorem complexSoundTarget_makes_the_readout_algebra_complex (h : ComplexSoundTarget F A) :
    ∃ j : A, (∀ a : A, j * a = a * j) ∧ j * j = -1 := by
  obtain ⟨Q⟩ := h
  obtain ⟨j, _, hc, hsq⟩ := the_readout_algebra_has_a_central_element_whose_square_is_minus_one Q
  exact ⟨j, hc, hsq⟩

end APFTarget.ComplexForm
