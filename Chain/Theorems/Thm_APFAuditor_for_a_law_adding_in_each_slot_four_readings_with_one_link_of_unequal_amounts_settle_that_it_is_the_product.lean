/-
name: APFAuditor_for_a_law_adding_in_each_slot_four_readings_with_one_link_of_unequal_amounts_settle_that_it_is_the_product
title: For a law that adds in each slot, four readings with one link of unequal amounts settle that it is the product
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 262 and 263, Closet branches auditor/262-e18ec1de and auditor/263-d26e65bc, 21 December 2026; private
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. A link of unequal amounts has a number whose imaginary part is not nought.
 2. A ring at 00 and that ring read through the link settle any map that adds.
 3. So a law adding in each slot is the product on every number exactly when four readings are right: the base pair, and
    the link moved through the pairing on the first, on the second and on both.
note: Adding in each slot is a condition of the comparison. The readings are tests of a formula, and no physical route to or from the link is shown. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_FourReadingsThroughOneLinkOfUnequalAmounts

set_option autoImplicit false

namespace Auditor262

open APFOccupant.AnyRings APFOriented

theorem usable (t : WayN 1 → ℤ) (h : unequal t) : (numN t 0).im ≠ 0 := by
  rw [(APFOccupant.J3.the_number_by_the_two_sides t).2]
  exact sub_ne_zero.mpr h.2.2.1

/-- One settled reading and its image span after multiplication by
    an explicitly nonzero integer. No division in the input lattice. -/
theorem span (l z : Z) :
    ((2*l.im : ℤ) : Z) * z =
      ((l.re+l.im)*z.re+(l.im-l.re)*z.im) • seed + (z.im-z.re) • (l * seed) := by
  apply Zsqrtd.ext <;> simp [seed] <;> ring

theorem two (l : Z) (hl : l.im ≠ 0) (f g : Z →+ Z) (h : f seed = g seed)
    (e : f (l*seed) = g (l*seed)) (z : Z) : f z = g z := by
  have same : f (((2*l.im : ℤ) : Z) * z) = g (((2*l.im : ℤ) : Z) * z) := by
    rw [span, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, h, e]
  rw [← zsmul_eq_mul, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul] at same
  have hne : ((2*l.im : ℤ) : Z) ≠ 0 := by exact_mod_cast mul_ne_zero (by decide : (2:ℤ) ≠ 0) hl
  exact mul_left_cancel₀ hne same

theorem four (l : Z) (hl : l.im ≠ 0) (f g : Pair)
    (h00 : f seed seed = g seed seed) (h10 : f (l*seed) seed = g (l*seed) seed)
    (h01 : f seed (l*seed) = g seed (l*seed))
    (h11 : f (l*seed) (l*seed) = g (l*seed) (l*seed)) (x y : Z) : f x y = g x y := by
  apply two l hl (f.flip y) (g.flip y) _ _ x
  · exact two l hl (f seed) (g seed) h00 h01 y
  · exact two l hl (f (l*seed)) (g (l*seed)) h10 h11 y

theorem test (t : WayN 1 → ℤ) (h : unequal t) (L : Z → Z)
    (hL : ∀ z, L z = numN t 0 * z) (B : Pair) :
    (B seed seed = seed * seed ∧ routes (fun x y => B x y) L) ↔
    ∀ x y, B x y = x*y := by
  constructor
  · rintro ⟨e,s,p,q⟩ x y
    simp only [hL, e] at s p q
    apply four _ (usable t h) B (AddMonoidHom.mul : Pair) e _ _ _ x y
    · change B (numN t 0 * seed) seed = numN t 0 * seed * seed
      rw [s]; ring
    · change B seed (numN t 0 * seed) = seed * (numN t 0 * seed)
      rw [p]; ring
    · change B (numN t 0 * seed) (numN t 0 * seed) = numN t 0 * seed * (numN t 0 * seed)
      rw [q]; ring
  · intro d
    refine ⟨d _ _, ?_⟩
    simp only [routes, d, hL]
    exact ⟨by ring, by ring, by ring⟩

end Auditor262
