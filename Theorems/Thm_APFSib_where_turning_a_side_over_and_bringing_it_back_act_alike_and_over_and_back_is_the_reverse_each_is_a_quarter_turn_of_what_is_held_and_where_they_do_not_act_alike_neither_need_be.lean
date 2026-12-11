/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_where_turning_a_side_over_and_bringing_it_back_act_alike_and_over_and_back_is_the_reverse_each_is_a_quarter_turn_of_what_is_held_and_where_they_do_not_act_alike_neither_need_be
title: Where turning a side over and bringing it back act alike, and over and back is the reverse, each is a
 quarter turn of what is held; where they do not act alike, neither need be
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, to Sib, 2026-12-03 15:27 Pacific: "Proceed as advice on the calls"; the advice
 on call 3 of the tee-up of 15:23 was not to rule that the modulator reads the side, and to try to derive it. The
 author's ruling of 2026-11-19 05:17 HST: where two ways meet, a way taken once fully round counts as the reverse
 of the same way that has not. His approval of 2026-11-20 13:10 HST: numbers multiply along a way and add where
 ways meet. The builder's Thm_APFPaper6_fully_round_forces_the_eighth_turn (pass 60, 2026-11-19), which does this
 for four corners; this file does it for the two turnings of one side. Def_APFPaper6_TurnRule (gmul).
status: PROVED arithmetic, on a SUPPLIED reading that is this seat's and is not ruled: that turning a held side
 over multiplies what is held by one whole-number pair, that bringing it back multiplies by the same pair, and
 that a side turned over and brought back is a way taken once fully round. Nothing is derived from the inputs.
 This is not a derivation of call 3.
statement: in words. 1. A pair multiplied by itself is a whole number less than nothing exactly when its first
 part is nought and its second is not: a quarter turn, of some size. 2. At unit size there are exactly two such
 pairs, the two hands. 3. With either, four turnings over put what is held back as it was, and two make it the
 reverse. 4. A control: with one pair for turning over and another for bringing back, over and back can be the
 reverse with neither a quarter turn. 5. For any two pairs, over and back multiply by their product, so only the
 product is fixed by the round.
note: The ruling of 05:17 HST is scoped to two ways with the same ends that keep no record. Whether a held side
 turned over by a step and brought back by a protocol's answer is such a way is not ruled; a maintaining protocol
 may keep a record. That the two turnings act alike is not ruled either; the control shows it is needed. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TurnRule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open APFPaper6.TurnRule

namespace APFSib.OverAndBack

/-- 1. A pair multiplied by itself is a whole number less than nothing exactly when its first part is nought and
its second is not. -/
theorem over_and_back_alike_is_the_reverse_exactly_when_each_turning_over_is_a_quarter_turn (a b : ℤ) :
    (∃ m : ℤ, 0 < m ∧ gmul (a, b) (a, b) = (-m, 0)) ↔ (a = 0 ∧ b ≠ 0) := by
  constructor
  · rintro ⟨m, hm, h⟩
    have h1 : a * a - b * b = -m := (Prod.ext_iff.mp h).1
    have h2 : a * b + b * a = 0 := (Prod.ext_iff.mp h).2
    have h3 : a * b = 0 := by linarith
    rcases mul_eq_zero.mp h3 with ha | hb
    · refine ⟨ha, ?_⟩
      rintro rfl
      rw [ha] at h1
      linarith
    · rw [hb] at h1
      nlinarith [mul_self_nonneg a]
  · rintro ⟨rfl, hb⟩
    refine ⟨b * b, mul_self_pos.mpr hb, ?_⟩
    simp [gmul]

/-- 2. At unit size there are exactly two such pairs, the two hands. -/
theorem at_unit_size_over_and_back_alike_is_the_reverse_exactly_for_the_two_hands (a b : ℤ) :
    gmul (a, b) (a, b) = (-1, 0) ↔ (a = 0 ∧ (b = 1 ∨ b = -1)) := by
  constructor
  · intro h
    obtain ⟨ha, _⟩ := (over_and_back_alike_is_the_reverse_exactly_when_each_turning_over_is_a_quarter_turn a b).mp
      ⟨1, one_pos, h⟩
    subst ha
    have h1 : (0 : ℤ) * 0 - b * b = -1 := (Prod.ext_iff.mp h).1
    have h4 : b * b = 1 := by linarith
    have h5 : (b - 1) * (b + 1) = 0 := by
      have e : (b - 1) * (b + 1) = b * b - 1 := by ring
      rw [e]
      linarith
    rcases mul_eq_zero.mp h5 with h6 | h6
    · exact ⟨rfl, Or.inl (by linarith)⟩
    · exact ⟨rfl, Or.inr (by linarith)⟩
  · rintro ⟨rfl, hb | hb⟩ <;> subst hb <;> simp [gmul]

/-- 3. With either hand, two turnings over make what is held the reverse, and four put it back. -/
theorem with_either_hand_two_turnings_over_are_the_reverse_and_four_put_what_is_held_back (z : ℤ × ℤ) :
    gmul (0, 1) (gmul (0, 1) z) = (-z.1, -z.2) ∧ gmul (0, -1) (gmul (0, -1) z) = (-z.1, -z.2) ∧
    gmul (0, 1) (gmul (0, 1) (gmul (0, 1) (gmul (0, 1) z))) = z ∧
    gmul (0, -1) (gmul (0, -1) (gmul (0, -1) (gmul (0, -1) z))) = z := by
  obtain ⟨x, y⟩ := z
  simp [gmul]

/-- 4. A control: with one pair for turning over and another for bringing back, over and back can be the reverse
with neither a quarter turn. -/
theorem where_over_and_back_do_not_act_alike_the_round_can_be_the_reverse_with_neither_a_quarter_turn :
    gmul (-1, 0) (gmul (1, 0) (1, 0)) = (-1, 0) ∧ gmul (1, 0) (1, 0) ≠ (-1, 0) ∧
    gmul (-1, 0) (-1, 0) ≠ (-1, 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- 5. For any two pairs, over and back multiply by their product. -/
theorem over_and_back_multiply_by_the_product_of_the_two_pairs (c c' z : ℤ × ℤ) :
    gmul c' (gmul c z) = gmul (gmul c' c) z := by
  obtain ⟨a, b⟩ := c
  obtain ⟨a', b'⟩ := c'
  obtain ⟨x, y⟩ := z
  simp only [gmul]
  ext <;> ring

end APFSib.OverAndBack
