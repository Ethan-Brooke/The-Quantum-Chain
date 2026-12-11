/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_a_number_is_off_the_eight_lines_exactly_when_the_mirror_takes_it_to_no_knock_of_itself_and_on_two_arms_the_knock_of_the_side_is_the_common_knock_after_two_knocks_of_one_arm
title: A number is off the eight lines exactly when the mirror takes it to no knock of itself. And on two arms the
 knock of the side is the common knock after two knocks of one arm, so the two circles share the half turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-03 20:34 Pacific: "Proceed", to this seat's next step of 20:00: to check
 whether the two halves are the Supplement's orientation double cover. A direction, NOT a ruling. The builder's
 discussion page of 20:19, section 4, question 1, kept open as information by his record 105. Paper 5's
 Supplement v7.33, lines 1809 to 1832 and 2058 to 2092, read on the author's computer. This seat's files of
 tonight on the square of a number and on the knock of the side, both imported.
status: PROVED, of whole-number pairs under gmul and of this seat's two-arm tables. SUPPLIED: gmul; the two arms
 and their tables. NOT shown: that a number off the eight lines never comes back to a plain size; that is typed
 for 2 + i only (this seat, 2026-11-27). No form of an input is typed or proposed.
statement: in words. The eight lines are the two axes and the two diagonals: a number is on them when one part is
 nought or the two parts are equal or opposite. The mirror reverses the second part.
 1. (a_number_done_four_times_has_second_part_four_times_the_product_of_its_parts_and_the_difference_of_their_squares)
    A number done four times has for its second part four times the product of its two parts and the
    difference of their squares. So it is a plain number of times doing nothing exactly on the eight lines.
 2. (the_two_parts_of_the_square_multiply_to_twice_that_product) The two parts of the square multiply to twice
    that product. So the square is off both axes exactly when the number is off the eight lines.
 3. (the_mirror_takes_a_number_to_a_knock_of_itself_exactly_on_the_eight_lines) The mirror takes a number to
    itself, to it knocked, to its reverse or to it knocked back, exactly on the eight lines.
 4. (two_and_one_is_off_the_eight_lines_and_three_the_knock_and_the_corner_are_on_them) The pair (2, 1) is off
    the eight lines, and its square is (3, 4). The pairs (3, 0), (0, 1) and (1, 1) are on them.
 5. (the_knock_of_one_arm_done_twice_is_the_first_arms_count_less_the_seconds_and_done_four_times_is_doing_nothing)
    On two arms: a knock of the second arm, done twice, is the first arm's count less the second's; done four
    times it is doing nothing. No sign is turned.
 6. (seen_along_the_next_axis_the_knock_of_the_side_is_the_common_knock_after_two_knocks_of_one_arm) After a
    turn to the next axis, the knock of the side is the common knock after two knocks of the second arm.
 7. (the_knock_of_the_side_twice_is_the_common_knock_twice_and_two_knocks_of_one_arm_twice_are_not_the_reverse)
    The knock of the side twice and the common knock twice are the same table, the reverse. Two knocks of one
    arm, done twice, are not the reverse.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_on_two_arms_the_knock_of_the_side_goes_with_the_common_knock_and_seen_along_the_next_axis_it_is_the_common_knock_on_one_arm_and_its_reverse_on_the_other
import Theorems.Thm_APFSib_the_square_of_a_two_part_number_reads_it_up_to_its_sign_a_knock_of_the_number_reverses_the_square_and_a_corner_of_the_number_is_a_quarter_turn_of_the_square

set_option autoImplicit false

namespace APFSib.GateAndHand

open Matrix APFSib.ChainJoined APFSib.ThreeAxes APFPaper6.TurnRule APFSib.SideKnockOnTwoArms

/-- Statement 1. -/
theorem a_number_done_four_times_has_second_part_four_times_the_product_of_its_parts_and_the_difference_of_their_squares
    (z : ℤ × ℤ) :
    (gmul (gmul z z) (gmul z z)).2 = 4 * (z.1 * z.2 * (z.1 * z.1 - z.2 * z.2)) := by
  simp only [gmul]
  ring

/-- Statement 2. -/
theorem the_two_parts_of_the_square_multiply_to_twice_that_product (z : ℤ × ℤ) :
    (gmul z z).1 * (gmul z z).2 = 2 * (z.1 * z.2 * (z.1 * z.1 - z.2 * z.2)) := by
  simp only [gmul]
  ring

/-- Statement 3. -/
theorem the_mirror_takes_a_number_to_a_knock_of_itself_exactly_on_the_eight_lines (z : ℤ × ℤ) :
    ((z.1, -z.2) = z ∨ (z.1, -z.2) = gmul (0, 1) z ∨ (z.1, -z.2) = -z ∨ (z.1, -z.2) = gmul (0, -1) z)
      ↔ z.1 * z.2 * (z.1 * z.1 - z.2 * z.2) = 0 := by
  obtain ⟨x, y⟩ := z
  simp only [gmul, Prod.mk.injEq, Prod.neg_mk]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · have hy : y = 0 := by omega
      rw [hy]; ring
    · have hx : x = -y := by omega
      rw [hx]; ring
    · have hx : x = 0 := by omega
      rw [hx]; ring
    · have hx : x = y := by omega
      rw [hx]; ring
  · intro h
    have h' : x * y * ((x - y) * (x + y)) = 0 := by
      have e : x * y * ((x - y) * (x + y)) = x * y * (x * x - y * y) := by ring
      rw [e]; exact h
    rcases mul_eq_zero.mp h' with hxy | hd
    · rcases mul_eq_zero.mp hxy with hx | hy
      · right; right; left
        exact ⟨by omega, trivial⟩
      · left
        exact ⟨trivial, by omega⟩
    · rcases mul_eq_zero.mp hd with hm | hp
      · right; right; right
        constructor <;> omega
      · right; left
        constructor <;> omega

/-- Statement 4. -/
theorem two_and_one_is_off_the_eight_lines_and_three_the_knock_and_the_corner_are_on_them :
    (2 : ℤ) * 1 * (2 * 2 - 1 * 1) ≠ 0 ∧ gmul (2, 1) (2, 1) = (3, 4) ∧
      (3 : ℤ) * 0 * (3 * 3 - 0 * 0) = 0 ∧ (0 : ℤ) * 1 * (0 * 0 - 1 * 1) = 0 ∧
      (1 : ℤ) * 1 * (1 * 1 - 1 * 1) = 0 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Statement 5. -/
theorem the_knock_of_one_arm_done_twice_is_the_first_arms_count_less_the_seconds_and_done_four_times_is_doing_nothing :
    (onArm₁ + knockBoth * onArm₂) * (onArm₁ + knockBoth * onArm₂) = onArm₁ - onArm₂ ∧
      (onArm₁ - onArm₂) * (onArm₁ - onArm₂) = (1 : Proc) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.sub_apply, knockBoth, onArm₁, onArm₂]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, onArm₁, onArm₂]

/-- Statement 6. -/
theorem seen_along_the_next_axis_the_knock_of_the_side_is_the_common_knock_after_two_knocks_of_one_arm :
    (meetAndPart * (onArm₁ + knockBoth * onArm₂))
        * !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]
      = knockBoth * ((onArm₁ + knockBoth * onArm₂) * (onArm₁ + knockBoth * onArm₂))
          * (meetAndPart * (onArm₁ + knockBoth * onArm₂)) := by
  rw [seen_along_the_next_axis_the_knock_of_the_side_is_the_common_knock_on_the_first_arm_and_its_reverse_on_the_second,
    (the_knock_of_one_arm_done_twice_is_the_first_arms_count_less_the_seconds_and_done_four_times_is_doing_nothing).1,
    Matrix.mul_sub]

/-- Statement 7. -/
theorem the_knock_of_the_side_twice_is_the_common_knock_twice_and_two_knocks_of_one_arm_twice_are_not_the_reverse :
    (!![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] : Proc)
        * !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] = knockBoth * knockBoth ∧
      (onArm₁ - onArm₂) * (onArm₁ - onArm₂) ≠ (-1 : Proc) := by
  constructor
  · rw [(the_knock_of_the_side_done_twice_is_the_reverse_and_it_keeps_the_weight).1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, knockBoth]
  · rw [(the_knock_of_one_arm_done_twice_is_the_first_arms_count_less_the_seconds_and_done_four_times_is_doing_nothing).2]
    intro h
    have h' := congrFun (congrFun h 0) 0
    norm_num at h'

end APFSib.GateAndHand
