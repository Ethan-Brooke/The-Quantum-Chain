/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_the_ratio_statements_for_original_field_and_joint_readings
title: Ratio in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, Ratio141.lean and its original source and build records.
statement: The same action also has a denominator-zero orbit and the all-zero orbit.
-/
import Definitions.Def_APFSeeker_TheRatioForOriginalFieldAndJointReadings

set_option autoImplicit false

namespace Seeker.Ratio141

open APFOccupant.AnyRings APFOccupant.ScaleReading

theorem axis_scale (k : ℤ) (hk : k ≠ 0) (a : GaussianInt) :
    axis ((k : GaussianInt) * a) ↔ axis a := by
  change k * a.re + (-1) * 0 * a.im = 0 ∨ k * a.im + 0 * a.re = 0 ↔ _
  simp [axis, hk]

theorem axis_turn (a : GaussianInt) : axis (⟨-a.im, a.re⟩ : GaussianInt) ↔ axis a := by
  simp [axis, or_comm]

theorem readingSource :
    ReadsThroughTheNumber reading (fun z => axis (z 0)) ∧ CallingOfTheWhole reading := by
  refine ⟨fun _ => rfl, ?_⟩
  intro t k hk
  unfold reading
  rw [the_number_of_the_whole_drawn_over_is_the_number_drawn_over,
    the_number_of_the_whole_drawn_over_is_the_number_drawn_over]
  apply propext
  exact (axis_scale _ (by omega) _).trans (axis_scale _ (by omega) _).symm

private theorem samples (k : Fin 2) :
    numN (diagonal false) k = (⟨1,1⟩ : GaussianInt) ∧
    numN (diagonal true) k = (⟨2,0⟩ : GaussianInt) := by
  fin_cases k <;> decide

theorem noFactor :
    ratioOfTwo (diagonal false) = ratioOfTwo (diagonal true) ∧
    ¬ reading (diagonal false) ∧ reading (diagonal true) ∧
    ¬ ∃ f : ℂ → Prop, ∀ t, reading t = f (ratioOfTwo t) := by
  have first : ¬ reading (diagonal false) := by
    change ¬ axis (numN (diagonal false) 0)
    rw [(samples 0).1]; unfold axis; decide
  have second : reading (diagonal true) := by
    change axis (numN (diagonal true) 0)
    rw [(samples 0).2]; unfold axis; decide
  have ratio : ratioOfTwo (diagonal false) = ratioOfTwo (diagonal true) := by
    unfold ratioOfTwo
    rw [(samples 0).1,(samples 1).1,(samples 0).2,(samples 1).2]
    have nonzero (g : GaussianInt) (h : g.re ≠ 0) : (g : ℂ) ≠ 0 := by
      intro he
      have hr := congrArg Complex.re he
      apply h
      rw [← GaussianInt.intCast_re, Complex.zero_re] at hr
      exact_mod_cast hr
    rw [div_self (nonzero _ (by decide)), div_self (nonzero _ (by decide))]
  refine ⟨ratio,first,second,?_⟩
  rintro ⟨f,hf⟩
  apply first
  rwa [hf, ratio, ← hf]

/-- Invariance under every nonzero common multiplier suffices on the denominator chart. -/
theorem chart {F B : Type*} [Field F] (r : F → F → B)
    (hr : ∀ c : F, c ≠ 0 → ∀ a b, r (c*a) (c*b) = r a b) :
    ∀ a b : F, b ≠ 0 → r a b = r (a/b) 1 := by
  intro a b hb
  simpa [div_eq_mul_inv, mul_comm, hb] using (hr b⁻¹ (inv_ne_zero hb) a b).symm

/-- The same action also has a denominator-zero orbit and the all-zero orbit. -/
theorem whole {F B : Type*} [Field F] [DecidableEq F] (r : F → F → B)
    (hr : ∀ c : F, c ≠ 0 → ∀ a b, r (c*a) (c*b) = r a b) (a b : F) :
    r a b = if b = 0 then (if a = 0 then r 0 0 else r 1 0) else r (a/b) 1 := by
  classical
  by_cases hb : b = 0
  · subst b
    by_cases ha : a = 0
    · simp [ha]
    · simpa [ha] using (hr a⁻¹ (inv_ne_zero ha) a 0).symm
  · simpa [hb] using chart r hr a b hb

end Seeker.Ratio141
