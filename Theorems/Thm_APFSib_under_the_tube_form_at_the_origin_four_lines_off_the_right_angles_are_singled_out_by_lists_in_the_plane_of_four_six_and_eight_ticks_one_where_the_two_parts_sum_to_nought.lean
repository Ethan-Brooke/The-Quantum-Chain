/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed, not filed in the tree)
name: APFSib_under_the_tube_form_at_the_origin_four_lines_off_the_right_angles_are_singled_out
title: Under the tube form, at the origin, four lines whose two numbers are not at right angles are singled out by short lists of ticks in the plane: the line where the two parts sum to nought, the line where they agree, the line where the part against is twice the part with, and the line where the part against is one plus i times the part with
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 13:37 Pacific: "Try the open work". The first test of
 effect saturation as typed by the builder (pass 278, row 105), and his pass 279 (row 106): a list that singles
 out a line off the right angles ticks along both axes of the plane. The four lists were found by this seat's
 search outside Lean, which reads at the starting place itself.
status: Theorems about the SUPPLIED world of record under the tube form.
statement: in words.
 1. The two squares of two whole numbers sum to nought exactly when both are nought.
 2. The list tick 0, tick 1, tick 0, tick 1 leaves at the origin, from a number held there alone, the part
    against the axis one plus i times the sum of the two parts; so with the making of the part against it, it
    singles out at the origin the line where the two parts sum to nought.
 3. The list tick 1, tick 0, tick 1, tick 0 leaves there the part against the axis minus one plus i times the
    part with minus the part against; so it singles out the line where the two parts agree.
 4. The list tick 1, tick 1, tick 0, tick 0, tick 1, tick 1, tick 0, tick 0 leaves there the part with the axis
    twice the part against minus four times the part with; so it singles out the line where the part against
    is twice the part with.
 5. The list tick 0, tick 1, tick 0, tick 1, tick 1, tick 1 leaves there the part against the axis twice one
    plus i times the part with, minus twice the part against; so it singles out the line where the part
    against is one plus i times the part with.
 6. Joined: SingledOut at the origin holds for all four lines. Each has a1 b1 + a2 b2 not nought, so none is
    at right angles, as pass 279 says such a line needs.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. The first test, every line
 singled out, stays open: these are four lines of it.
-/
import Theorems.Thm_APFOne_under_the_tube_form_at_every_place_the_two_lines_where_one_part_is_nought_are_singled_out_by_a_making_alone

set_option autoImplicit false

open APFOne.TubeForm APFOne.TubeForm.FirstTest APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFSib.TubeFirstTest

/-- The value one in four, read as a count. -/
theorem val_one_in_four : (1 : ZMod 4).val = 1 := rfl

/-- The value two in four, read as a count. -/
theorem val_two_in_four : (2 : ZMod 4).val = 2 := rfl

/-- Minus two in four, read as a count. -/
theorem val_neg_two_in_four : (-2 : ZMod 4).val = 2 := rfl

/-- 1. Two squares sum to nought exactly when both numbers are nought. -/
theorem two_squares_sum_to_nought (a b : ℤ) : a ^ 2 + b ^ 2 = 0 ↔ a = 0 ∧ b = 0 :=
  two_squares_nought a b

/-- 2. What tick 0, tick 1, tick 0, tick 1 leaves at the origin. -/
theorem four_ticks_alternating_from_the_first_axis_at_the_origin (v : Num4) :
    APFOne.Mirror.runThrough tubeFormLinks [.tick 0, .tick 1, .tick 0, .tick 1] (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩ =
      ⟨2 * v.r, 2 * v.x, v.r + v.y - v.x - v.z, v.r + v.x + v.y + v.z⟩ := by
  simp [APFOne.Mirror.runThrough, tickThrough, tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, val_one_in_four, iTurn, turnInPlace, qmul]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- 2. So the line where the two parts sum to nought is singled out at the origin. -/
theorem the_line_where_the_two_parts_sum_to_nought_is_singled_out_at_the_origin :
    SingledOut ⟨0, 0, 0⟩ 1 0 1 0 := by
  refine ⟨[.tick 0, .tick 1, .tick 0, .tick 1], false, fun v => ?_⟩
  simp only [recordWeightAt, four_ticks_alternating_from_the_first_axis_at_the_origin,
    APFPaper6.MarkWorld.partOn, weight, OnLine]
  have e : (0 : ℤ) ^ 2 + 0 ^ 2 + (v.r + v.y - v.x - v.z) ^ 2 + (v.r + v.x + v.y + v.z) ^ 2 =
      (v.r + v.y - v.x - v.z) ^ 2 + (v.r + v.x + v.y + v.z) ^ 2 := by ring
  rw [e, two_squares_sum_to_nought]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- 3. What tick 1, tick 0, tick 1, tick 0 leaves at the origin. -/
theorem four_ticks_alternating_from_the_second_axis_at_the_origin (v : Num4) :
    APFOne.Mirror.runThrough tubeFormLinks [.tick 1, .tick 0, .tick 1, .tick 0] (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩ =
      ⟨2 * v.r, 2 * v.x, -v.r - v.x + v.y + v.z, v.r - v.x - v.y + v.z⟩ := by
  simp [APFOne.Mirror.runThrough, tickThrough, tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, val_one_in_four, Function.iterate_succ_apply', iTurn, turnInPlace, qmul]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- 3. So the line where the two parts agree is singled out at the origin. -/
theorem the_line_where_the_two_parts_agree_is_singled_out_at_the_origin :
    SingledOut ⟨0, 0, 0⟩ 1 0 (-1) 0 := by
  refine ⟨[.tick 1, .tick 0, .tick 1, .tick 0], false, fun v => ?_⟩
  simp only [recordWeightAt, four_ticks_alternating_from_the_second_axis_at_the_origin,
    APFPaper6.MarkWorld.partOn, weight, OnLine]
  have e : (0 : ℤ) ^ 2 + 0 ^ 2 + (-v.r - v.x + v.y + v.z) ^ 2 + (v.r - v.x - v.y + v.z) ^ 2 =
      (-v.r - v.x + v.y + v.z) ^ 2 + (v.r - v.x - v.y + v.z) ^ 2 := by ring
  rw [e, two_squares_sum_to_nought]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- 4. What tick 1, tick 1, tick 0, tick 0, tick 1, tick 1, tick 0, tick 0 leaves at the origin. -/
theorem eight_ticks_in_pairs_at_the_origin (v : Num4) :
    APFOne.Mirror.runThrough tubeFormLinks
        [.tick 1, .tick 1, .tick 0, .tick 0, .tick 1, .tick 1, .tick 0, .tick 0] (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩ =
      ⟨-4 * v.r + 2 * v.y, -4 * v.x + 2 * v.z, 2 * v.r - 4 * v.y, 2 * v.x - 4 * v.z⟩ := by
  simp [APFOne.Mirror.runThrough, tickThrough, tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, val_one_in_four, val_two_in_four, val_neg_two_in_four, Function.iterate_succ_apply', iTurn,
    turnInPlace, qmul]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- 4. So the line where the part against is twice the part with is singled out at the origin. -/
theorem the_line_where_the_part_against_is_twice_the_part_with_is_singled_out_at_the_origin :
    SingledOut ⟨0, 0, 0⟩ (-2) 0 1 0 := by
  refine ⟨[.tick 1, .tick 1, .tick 0, .tick 0, .tick 1, .tick 1, .tick 0, .tick 0], true, fun v => ?_⟩
  simp only [recordWeightAt, eight_ticks_in_pairs_at_the_origin, APFPaper6.MarkWorld.partOn, weight, OnLine]
  have e : (-4 * v.r + 2 * v.y) ^ 2 + (-4 * v.x + 2 * v.z) ^ 2 + (0 : ℤ) ^ 2 + 0 ^ 2 =
      (-4 * v.r + 2 * v.y) ^ 2 + (-4 * v.x + 2 * v.z) ^ 2 := by ring
  rw [e, two_squares_sum_to_nought]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- 5. What tick 0, tick 1, tick 0, tick 1, tick 1, tick 1 leaves at the origin. -/
theorem six_ticks_at_the_origin (v : Num4) :
    APFOne.Mirror.runThrough tubeFormLinks
        [.tick 0, .tick 1, .tick 0, .tick 1, .tick 1, .tick 1] (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩ =
      ⟨v.r - 3 * v.x + 3 * v.y - v.z, 3 * v.r + v.x + v.y + 3 * v.z, 2 * v.r - 2 * v.x - 2 * v.y,
        2 * v.r + 2 * v.x - 2 * v.z⟩ := by
  simp [APFOne.Mirror.runThrough, tickThrough, tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, val_one_in_four, iTurn, turnInPlace, qmul]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- 5. So the line where the part against is one plus i times the part with is singled out at the origin. -/
theorem the_line_where_the_part_against_is_one_plus_i_times_the_part_with_is_singled_out_at_the_origin :
    SingledOut ⟨0, 0, 0⟩ 1 1 (-1) 0 := by
  refine ⟨[.tick 0, .tick 1, .tick 0, .tick 1, .tick 1, .tick 1], false, fun v => ?_⟩
  simp only [recordWeightAt, six_ticks_at_the_origin, APFPaper6.MarkWorld.partOn, weight, OnLine]
  have e : (0 : ℤ) ^ 2 + 0 ^ 2 + (2 * v.r - 2 * v.x - 2 * v.y) ^ 2 + (2 * v.r + 2 * v.x - 2 * v.z) ^ 2 =
      (2 * v.r - 2 * v.x - 2 * v.y) ^ 2 + (2 * v.r + 2 * v.x - 2 * v.z) ^ 2 := by ring
  rw [e, two_squares_sum_to_nought]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- 6. Joined: the four lines are singled out at the origin, and none is at right angles. -/
theorem four_lines_off_the_right_angles_are_singled_out_at_the_origin :
    SingledOut ⟨0, 0, 0⟩ 1 0 1 0 ∧ SingledOut ⟨0, 0, 0⟩ 1 0 (-1) 0 ∧ SingledOut ⟨0, 0, 0⟩ (-2) 0 1 0 ∧
      SingledOut ⟨0, 0, 0⟩ 1 1 (-1) 0 ∧
      (1 : ℤ) * 1 + 0 * 0 ≠ 0 ∧ (1 : ℤ) * (-1) + 0 * 0 ≠ 0 ∧ (-2 : ℤ) * 1 + 0 * 0 ≠ 0 ∧
      (1 : ℤ) * (-1) + 1 * 0 ≠ 0 :=
  ⟨the_line_where_the_two_parts_sum_to_nought_is_singled_out_at_the_origin,
    the_line_where_the_two_parts_agree_is_singled_out_at_the_origin,
    the_line_where_the_part_against_is_twice_the_part_with_is_singled_out_at_the_origin,
    the_line_where_the_part_against_is_one_plus_i_times_the_part_with_is_singled_out_at_the_origin,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

end APFSib.TubeFirstTest
