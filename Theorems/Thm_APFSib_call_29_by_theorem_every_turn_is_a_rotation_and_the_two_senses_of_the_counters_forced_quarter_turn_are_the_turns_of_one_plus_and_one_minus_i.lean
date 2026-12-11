/-
APF Foundation Ledger — theorem node (Sib, counting pass 2, 2026-12-11; not gated, not reviewed)
name: APFSib_call_29_by_theorem_every_turn_is_a_rotation_and_the_two_senses_of_the_counters_forced_quarter_turn_are_the_turns_of_one_plus_and_one_minus_i
title: Call 29 by theorem: every turn is a rotation, and the two senses of the counter's forced quarter turn are the turns of one plus i and one minus i
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 08:00 ("Yes, proceed"), to this seat's line: tie row 550's turn to the
 counter's quarter turn, so the name becomes a theorem and call 29 leaves by proof (record 147). Call 29 (record
 121): "A loop's turn is its number against its mirror", counted under record 125 as the meaning of the end's word
 "turn" (record 143, BASIS 38 §4). Built on the master's turnOf (row 550's definition file) and counting pass 1.
status: PROVED (standard axioms). Of any Gaussian number and any pair of readings.
statement: (0) The turn of a nonzero number is the number over its mirror. (1) Every turn is a rotation: multiplying
 by it keeps every size. (2) The turn of one plus i is i; of one minus i, minus i. (3) On a pair of readings read as
 signs, the counter's forced quarter turn is multiplication by the turn of one minus i, and its other sense by the
 turn of one plus i. (4) A quarter turn of a number is a half turn of its turn.
note: What it gives call 29. The quantity row 550 names a turn is, by theorem, a rotation of the plane of a pair of
 readings, and at its least case it is exactly the quarter turn that counting by halves forces (counting pass 1,
 item 5), up to the same sense. So the word "turn" in the circle's end has its meaning from theorems, not from the
 ruling alone. Whether that removes call 29 from the count is for the builder's count walk under records 125 and
 147, and the author's word.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_CrossingsAsMapsOfTheCalculusAHopsMapARunsMapAndNumberAndTheTurnNamed
import Theorems.Thm_APFSib_counting_by_halves_needs_memory_and_turns_now_and_next_by_a_quarter_and_the_square_roots_of_crossing_both_are_exactly_the_two_quarter_turns

set_option autoImplicit false

namespace APFSib.TurnFromCounting

open APFOccupant.Crossings APFSib.Counting Complex

/-- The turn of a nonzero number, as a complex number: the number over its mirror. -/
theorem turnOf_eq (z : GaussianInt) (hz : (z : ℂ) ≠ 0) : ((turnOf z : Circle) : ℂ) = z / (starRingEnd ℂ) z := by
  simp only [turnOf, dif_neg hz, Circle.coe_inv]
  show ((starRingEnd ℂ) (z : ℂ) / z)⁻¹ = _
  rw [inv_div]

/-- **1. Every turn is a rotation:** multiplying by a turn keeps every size. -/
theorem every_turn_keeps_size (z : GaussianInt) (w : ℂ) : ‖((turnOf z : Circle) : ℂ) * w‖ = ‖w‖ := by
  rw [norm_mul, Circle.norm_coe, one_mul]

/-- **2. The turn of one plus i is i, and of one minus i is minus i.** -/
theorem the_turn_of_one_plus_i_is_i : ((turnOf ⟨1, 1⟩ : Circle) : ℂ) = I := by
  have hz : ((⟨1, 1⟩ : GaussianInt) : ℂ) ≠ 0 := by
    rw [GaussianInt.toComplex_def']; intro h; have := congrArg Complex.re h; simp at this
  rw [turnOf_eq _ hz, GaussianInt.toComplex_def']
  have h2 : (1 : ℂ) - I ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
  simp only [Int.cast_one, one_mul, map_add, map_one, conj_I]
  rw [div_eq_iff (by simpa [sub_eq_add_neg] using h2)]
  ring_nf; rw [I_sq]; ring

theorem the_turn_of_one_minus_i_is_minus_i : ((turnOf ⟨1, -1⟩ : Circle) : ℂ) = -I := by
  have hz : ((⟨1, -1⟩ : GaussianInt) : ℂ) ≠ 0 := by
    rw [GaussianInt.toComplex_def']; intro h; have := congrArg Complex.re h; simp at this
  rw [turnOf_eq _ hz, GaussianInt.toComplex_def']
  have h2 : (1 : ℂ) + I ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
  simp only [Int.cast_one, Int.cast_neg, neg_mul, one_mul, map_add, map_one, map_neg, conj_I, neg_neg]
  rw [div_eq_iff h2]
  ring_nf; rw [I_sq]; ring

/-- **3. On the pair of readings, those two turns are the two senses of the counter's forced quarter turn.** -/
theorem the_counters_quarter_turn_is_the_turn_of_one_minus_i (p : Bool × Bool) :
    ((asNumber (quarter p) : GaussianInt) : ℂ) = ((turnOf ⟨1, -1⟩ : Circle) : ℂ) * (asNumber p : ℂ) := by
  rw [the_turn_of_one_minus_i_is_minus_i, read_as_signs_the_quarter_turn_multiplies_by_minus_i p]
  rw [map_mul, map_neg, show ((⟨0, 1⟩ : GaussianInt) : ℂ) = I by rw [GaussianInt.toComplex_def']; simp]

theorem the_other_sense_is_the_turn_of_one_plus_i (p : Bool × Bool) :
    ((asNumber (quarter' p) : GaussianInt) : ℂ) = ((turnOf ⟨1, 1⟩ : Circle) : ℂ) * (asNumber p : ℂ) := by
  rw [the_turn_of_one_plus_i_is_i]
  have : asNumber (quarter' p) = ⟨0, 1⟩ * asNumber p := by revert p; decide +kernel
  rw [this, map_mul, show ((⟨0, 1⟩ : GaussianInt) : ℂ) = I by rw [GaussianInt.toComplex_def']; simp]

/-- **4. A quarter turn of a number is a half turn of its turn.** -/
theorem a_quarter_turn_of_a_number_is_a_half_turn_of_its_turn (z : GaussianInt) (hz : (z : ℂ) ≠ 0) :
    ((turnOf (⟨0, 1⟩ * z) : Circle) : ℂ) = -((turnOf z : Circle) : ℂ) := by
  have hI : ((⟨0, 1⟩ : GaussianInt) : ℂ) = I := by rw [GaussianInt.toComplex_def']; simp
  have hiz : ((⟨0, 1⟩ * z : GaussianInt) : ℂ) ≠ 0 := by
    rw [map_mul, hI]; exact mul_ne_zero I_ne_zero hz
  rw [turnOf_eq _ hiz, turnOf_eq _ hz]
  rw [map_mul, hI, map_mul, conj_I]
  have hc : (starRingEnd ℂ) (z : ℂ) ≠ 0 := by rwa [map_ne_zero]
  field_simp

end APFSib.TurnFromCounting
