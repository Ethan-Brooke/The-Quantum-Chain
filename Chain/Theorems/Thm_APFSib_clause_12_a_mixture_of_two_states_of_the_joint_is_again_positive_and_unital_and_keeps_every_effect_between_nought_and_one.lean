/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed)
name: APFSib_clause_12_a_mixture_of_two_states_of_the_joint_is_again_positive_and_unital_and_keeps_every_effect_between_nought_and_one
title: K2 clause 12, mixtures: a mixture of two positive unital functionals on the joint's matrices, with weights t and 1 - t between nought and one, is again positive and unital, and reads every effect between nought and one
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Amendment E, item E-S3, third small item (taken by the author 2026-11-27 22:05 Pacific: "I
 take E"), and the author's "Proceed" of 2026-11-28 06:26. This seat's S5 against row 85, point 4: clause 12 is met
 for vector states, one functional per held joint of nonzero weight. Clause 12 in the K labels: "every physical state
 extends to a positive unital functional on the physical operator system". The joint's matrices and IsEffectM as
 defined in Def_APFSib_TheJointAtAPlaceAsFourComplexNumbersAndTheMatricesOfWhatActsOnIt.
status: Ordinary mathematics on the joint's matrices. Nothing is derived from the inputs. Nothing here says that a
 mixture is a physical state of the world of record, or that a weight is a probability.
statement: in words.
 1. If two real-linear functionals on the joint's matrices each send the identity to one and every Mᴴ M to a number
    not below nought, then so does t times the first plus 1 - t times the second, for t between nought and one.
 2. If each reads every effect between nought and one, so does the mixture.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K2, or clause 12, is discharged.
-/
import Definitions.Def_APFSib_TheJointAtAPlaceAsFourComplexNumbersAndTheMatricesOfWhatActsOnIt

set_option autoImplicit false

namespace APFSib.Clause12

open APFSib.Place Matrix

/-- 1. A mixture of two positive unital functionals is positive and unital. -/
theorem a_mixture_of_two_positive_unital_functionals_is_positive_and_unital
    (ω₁ ω₂ : Matrix Ix Ix ℂ →ₗ[ℝ] ℝ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h₁ : ω₁ 1 = 1 ∧ ∀ M : Matrix Ix Ix ℂ, 0 ≤ ω₁ (Mᴴ * M))
    (h₂ : ω₂ 1 = 1 ∧ ∀ M : Matrix Ix Ix ℂ, 0 ≤ ω₂ (Mᴴ * M)) :
    (t • ω₁ + (1 - t) • ω₂) 1 = 1 ∧ ∀ M : Matrix Ix Ix ℂ, 0 ≤ (t • ω₁ + (1 - t) • ω₂) (Mᴴ * M) := by
  refine ⟨?_, fun M => ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h₁.1, h₂.1]
    ring
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have a := h₁.2 M
    have b := h₂.2 M
    have c : 0 ≤ 1 - t := by linarith
    positivity

/-- 2. A mixture of two functionals that read every effect between nought and one reads every effect so. -/
theorem a_mixture_reads_every_effect_between_nought_and_one
    (ω₁ ω₂ : Matrix Ix Ix ℂ →ₗ[ℝ] ℝ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h₁ : ∀ e : Matrix Ix Ix ℂ, IsEffectM e → 0 ≤ ω₁ e ∧ ω₁ e ≤ 1)
    (h₂ : ∀ e : Matrix Ix Ix ℂ, IsEffectM e → 0 ≤ ω₂ e ∧ ω₂ e ≤ 1) :
    ∀ e : Matrix Ix Ix ℂ, IsEffectM e →
      0 ≤ (t • ω₁ + (1 - t) • ω₂) e ∧ (t • ω₁ + (1 - t) • ω₂) e ≤ 1 := by
  intro e he
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  obtain ⟨a0, a1⟩ := h₁ e he
  obtain ⟨b0, b1⟩ := h₂ e he
  have c : 0 ≤ 1 - t := by linarith
  constructor
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_left a1 ht0, mul_le_mul_of_nonneg_left b1 c]

end APFSib.Clause12
