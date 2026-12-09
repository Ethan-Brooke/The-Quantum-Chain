/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_the_ring_is_the_round_of_the_three_axes_six_turns_to_the_next_axis_are_eight_times_the_common_knock_twelve_the_reverse_and_a_knock_of_both_modulators_reads_as_two_rounds
title: The ring found on file, said on two arms: the round of the three axes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-03 15:54 Pacific: "find the ring, we already have it".
 A direction and no ruling. ON FILE ALREADY, and only said again here in the terms of today's chain: this
 seat's six_turns_are_eight_times_the_common_quarter_turn and relay_cube of 27 November, in the world of two
 ways at a place; the builder's four_rounds_of_the_three_axes_are_the_reverse; this seat's file of 2 December
 on four rounds in the mark world. This seat's files of today on the three axes and on two modulators.
status: PROVED as stated. Built at this seat with no message. The tables are the turn to the next axis read
 part for part, in place. The turn is the builder's, derived by him in November on the author's rulings; it
 is not derived from the inputs here. The reading of two modulators as a number is the builder's definition
 and is not ruled.
statement: in words. On two arms, in place. Three turns to the next axis are twice doing nothing and the
 common knock together. Six are eight times the common knock. Twelve are the reverse, sixty-four times.
 Twenty-four put everything back, 4096 times. Read part for part: six turns of any number held at a place
 are eight times its common knock. So with the rings settled, six turns of the number two modulators read as
 are eight times that number after a knock of both. A knock of both modulators reads as two rounds of the
 three axes, up to size. Not derived here: that any distinction's side is the input of a modulator, and
 that the number at a place is two modulators.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_counts_on_the_two_arms_along_the_three_axes_in_place_generate_the_common_knock_with_doing_nothing_the_turn_to_the_next_axis_and_that_turn_done_twice_the_only_processes_asked
import Theorems.Thm_APFSib_two_modulators_read_as_the_two_arms_a_knock_of_both_is_the_common_knock_a_knock_of_one_is_the_knock_of_one_arm_and_under_the_seven_hypotheses_a_knock_of_both_is_the_complex_unit

set_option autoImplicit false

namespace APFSib.RoundsRing
open Matrix APFSib.ChainJoined APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.TwoWays APFSib.NumberAsArms
open APFMark.Inside APFMark.Wired APFSib.ThreeAxes APFSib.ModulatorsAsArms

/-- Three turns to the next axis are twice doing nothing and the common knock together. -/
theorem three_turns_to_the_next_axis_as_a_process_on_two_arms_are_twice_doing_nothing_and_the_common_knock :
    (meetAndPart * (onArm₁ + knockBoth * onArm₂)) ^ 3 = (2 : ℝ) • ((1 : Proc) + knockBoth) := by
  rw [the_turn_to_the_next_axis_as_a_process_on_two_arms_is_one_table, pow_succ, pow_two,
    that_process_done_twice_is_one_table]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [knockBoth] <;> norm_num

/-- Six turns to the next axis are eight times the common knock. -/
theorem six_turns_to_the_next_axis_as_a_process_on_two_arms_are_eight_times_the_common_knock :
    (meetAndPart * (onArm₁ + knockBoth * onArm₂)) ^ 6 = (8 : ℝ) • knockBoth := by
  rw [show (meetAndPart * (onArm₁ + knockBoth * onArm₂)) ^ 6 =
      ((meetAndPart * (onArm₁ + knockBoth * onArm₂)) ^ 3) ^ 2 from by rw [← pow_mul],
    three_turns_to_the_next_axis_as_a_process_on_two_arms_are_twice_doing_nothing_and_the_common_knock,
    pow_two]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [knockBoth] <;> norm_num

/-- Twelve turns to the next axis are the reverse, sixty-four times. -/
theorem twelve_turns_to_the_next_axis_as_a_process_on_two_arms_are_the_reverse_sixty_four_times :
    (meetAndPart * (onArm₁ + knockBoth * onArm₂)) ^ 12 = (-64 : ℝ) • (1 : Proc) := by
  rw [show (meetAndPart * (onArm₁ + knockBoth * onArm₂)) ^ 12 =
      ((meetAndPart * (onArm₁ + knockBoth * onArm₂)) ^ 6) ^ 2 from by rw [← pow_mul],
    six_turns_to_the_next_axis_as_a_process_on_two_arms_are_eight_times_the_common_knock, pow_two,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, the_common_knock_done_twice_is_minus_the_unit, smul_neg,
    ← neg_smul]
  norm_num

/-- Twenty-four turns to the next axis put everything back, 4096 times. -/
theorem twenty_four_turns_to_the_next_axis_as_a_process_on_two_arms_put_everything_back_4096_times :
    (meetAndPart * (onArm₁ + knockBoth * onArm₂)) ^ 24 = (4096 : ℝ) • (1 : Proc) := by
  rw [show (meetAndPart * (onArm₁ + knockBoth * onArm₂)) ^ 24 =
      ((meetAndPart * (onArm₁ + knockBoth * onArm₂)) ^ 12) ^ 2 from by rw [← pow_mul],
    twelve_turns_to_the_next_axis_as_a_process_on_two_arms_are_the_reverse_sixty_four_times, pow_two,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one]
  norm_num

/-- Read part for part, six turns to the next axis of a number held at a place are eight times its common
knock. -/
theorem read_part_for_part_six_turns_to_the_next_axis_of_a_number_are_eight_times_its_common_knock
    (q : Num4) :
    armsPlain (relay (relay (relay (relay (relay (relay q)))))) =
      (8 : ℝ) • (knockBoth *ᵥ armsPlain q) := by
  simp only [read_part_for_part_the_turn_to_the_next_axis_is_that_process]
  rw [← Matrix.smul_mulVec,
    ← six_turns_to_the_next_axis_as_a_process_on_two_arms_are_eight_times_the_common_knock]
  simp only [Matrix.mulVec_mulVec, pow_succ, pow_zero, one_mul, Matrix.mul_assoc]

/-- With the rings settled, six turns to the next axis of the number two modulators read as are eight times
that number after a knock of both. -/
theorem with_the_rings_settled_six_turns_to_the_next_axis_of_the_number_two_modulators_read_as_are_eight_times_that_number_after_a_knock_of_both
    (z1 z2 : APFMark.Wired.St modulator) (h1 : APFPaper5.K1.SideAndRing.held (readsCell z1))
    (h2 : APFPaper5.K1.SideAndRing.held (readsCell z2)) :
    armsPlain (relay (relay (relay (relay (relay (relay (numOfTwo z1 z2))))))) =
      (8 : ℝ) • armsPlain (numOfTwo (knockIn cellIn z1) (knockIn cellIn z2)) := by
  rw [read_part_for_part_six_turns_to_the_next_axis_of_a_number_are_eight_times_its_common_knock,
    with_the_rings_settled_a_knock_of_both_modulators_is_the_common_knock_of_the_two_arms z1 z2 h1 h2]

end APFSib.RoundsRing
