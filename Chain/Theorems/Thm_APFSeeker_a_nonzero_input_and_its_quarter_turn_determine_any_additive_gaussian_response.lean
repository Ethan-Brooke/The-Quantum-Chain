/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 133
name: APFSeeker_a_nonzero_input_and_its_quarter_turn_determine_any_additive_gaussian_response
title: Two nonzero quarter-related inputs determine an additive Gaussian response
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 133. Paper 24 Supplement v1.5 and the settled B06 knock comparison.
statement: Agreement at q and i q for nonzero q forces equality of two supplied additive maps.
-/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Seeker.TurnReading133

theorem additiveMapsAgreeFromTwoInputs (f g : GaussianInt →+ GaussianInt)
    (q : GaussianInt) (hq : q ≠ 0)
    (h₀ : f q = g q) (h₁ : f (⟨0, 1⟩ * q) = g (⟨0, 1⟩ * q)) :
    f = g := by
  have onMultiples (w : GaussianInt) : f (q * w) = g (q * w) := by
    have split : w = ((w.re : ℤ) : GaussianInt) +
        (⟨0, 1⟩ : GaussianInt) * ((w.im : ℤ) : GaussianInt) := by
      ext <;> simp
    have combine : q * w = w.re • q + w.im • ((⟨0, 1⟩ : GaussianInt) * q) := by
      calc
        _ = q * (((w.re : ℤ) : GaussianInt) +
            (⟨0, 1⟩ : GaussianInt) * ((w.im : ℤ) : GaussianInt)) := congrArg (q * ·) split
        _ = _ := by simp only [zsmul_eq_mul]; ring
    rw [combine, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, h₀, h₁]
  have normNonzero : (q.norm : GaussianInt) ≠ 0 := by
    exact_mod_cast GaussianInt.norm_eq_zero.not.mpr hq
  apply AddMonoidHom.ext
  intro z
  apply mul_left_cancel₀ normNonzero
  have scaled (h : GaussianInt →+ GaussianInt) :
      (q.norm : GaussianInt) * h z = h (q * (star q * z)) := by
    calc
      _ = h ((q.norm : GaussianInt) * z) := by
        simp only [← zsmul_eq_mul, map_zsmul]
      _ = _ := by rw [Zsqrtd.norm_eq_mul_conj, mul_assoc]
  rw [scaled f, scaled g]
  exact onMultiples (star q * z)

/-- The multiplier is arbitrary. The quarter-turn case takes a = i. -/
theorem multiplierDeterminedByTwoInputs (f : GaussianInt →+ GaussianInt)
    (q a : GaussianInt) (hq : q ≠ 0)
    (h₀ : f q = a * q) (h₁ : f (⟨0, 1⟩ * q) = a * (⟨0, 1⟩ * q)) :
    f = AddMonoidHom.mulLeft a :=
  additiveMapsAgreeFromTwoInputs f (AddMonoidHom.mulLeft a) q hq h₀ h₁


end Seeker.TurnReading133
