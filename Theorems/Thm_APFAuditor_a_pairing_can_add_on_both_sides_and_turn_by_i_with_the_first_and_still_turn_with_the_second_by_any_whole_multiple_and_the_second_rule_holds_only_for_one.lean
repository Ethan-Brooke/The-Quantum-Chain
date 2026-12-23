/-
name: APFAuditor_a_pairing_can_add_on_both_sides_and_turn_by_i_with_the_first_and_still_turn_with_the_second_by_any_whole_multiple_and_the_second_rule_holds_only_for_one
title: A pairing can add on both sides and turn by i with the first, and still turn with the second by any whole multiple, and the second rule holds only for one
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 242, 21 December 2026, Closet auditor/242, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. common, second: for every whole number m, the pairing that stretches the second's side part by m adds on both sides, turns by i with the first, is right against one, and is the same in the mirrored chart.
 2. exact: it turns by i with the second exactly when m is one.
 3. mirror, positiveStretch: m of minus one is the mirrored pairing; and with m of two the way round is right and the size is not.
note: So one order of reading for all occupants does not by itself give the second's turn. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_APairingThatStretchesTheSecondsSidePartByAWholeNumber

set_option autoImplicit false

namespace Auditor.Orientation242

open APFOccupant.Crossings APFSib.TheFoldFromTheRule

theorem common (m : ℤ) :
    (∀ x y w, B m (x+y) w = B m x w + B m y w) ∧
    (∀ z x y, B m z (x+y) = B m z x + B m z y) ∧
    (∀ u v w, B m (u + iG*v) w = B m u w + iG * B m v w) ∧
    (∀ z, B m z 1 = z) ∧
    (∀ z w, B m (star z) (star w) = star (B m z w)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intros; simp only [B, add_mul]
  · intro z x y
    have k : (⟨(x+y).re, m*(x+y).im⟩ : G) =
        (⟨x.re, m*x.im⟩ : G) + (⟨y.re, m*y.im⟩ : G) := by ext <;> simp [mul_add]
    simp only [B, k, mul_add]
  · intros; unfold B; ring
  · intro z
    have e : (⟨(1:G).re,m*(1:G).im⟩ : G) = 1 := by ext <;> simp
    simp only [B,e,mul_one]
  · intro z w
    have k : (⟨(star w).re, m*(star w).im⟩ : G) = star (⟨w.re, m*w.im⟩ : G) := by
      ext <;> simp
    simp only [B, star_mul,k,mul_comm]

theorem second (m : ℤ) : B m 1 iG = (⟨0,m⟩ : G) := by
  simp [B,iG]

theorem exact (m : ℤ) :
    (∀ z u v, B m z (u+iG*v) = B m z u + iG*B m z v) ↔ m = 1 := by
  constructor
  · intro h
    have e := a_pairing_that_keeps_the_second_ways_rule_turns_with_the_joint (B m)
      (common m).2.1 h 1 1
    rw [mul_one,second,(common m).2.2.2.1, mul_one] at e
    exact congrArg Zsqrtd.im e
  · rintro rfl z u v
    have k (x y : G) : B 1 x y = x*y := by simp [B]
    simp only [k]; ring

theorem mirror (z w : G) : B (-1) z w = z * star w := by
  have k : (⟨w.re,-1*w.im⟩ : G) = star w := by ext <;> simp
  rw [B,k]

theorem positiveStretch :
    (B 2 1 iG).im > 0 ∧ ¬ (∀ z u v, B 2 z (u+iG*v) = B 2 z u + iG*B 2 z v) := by
  rw [second,exact]
  decide

end Auditor.Orientation242
