/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_among_whole_rounds_of_the_three_axes_those_that_done_twice_are_the_reverse_up_to_size_are_two_rounds_and_its_odd_repeats_each_the_common_knock_up_to_size_in_one_sense_or_the_other
title: Half of the reverse, among whole rounds of the three axes, is the common knock up to size
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-03 16:27 Pacific, "proceed", to this seat's line "try
 the last join from your ruling of 19 November that once fully round is the reverse". A direction and no
 ruling. This seat's file of today on the ring as the round of the three axes, imported. The ruling of 19
 November 05:17 HST is NOT typed here and is not used as a hypothesis of any theorem.
status: PROVED as stated. Built at this seat with no message. Said only of whole rounds, on two arms, in place.
 Nothing is derived from the inputs. Not a derivation that the step which turns a held side over is two
 rounds: that it is a whole number of rounds, that the bringing back is the same number, and that over and
 back is the reverse, are the hypothesis of the equivalence and are not shown of any world.
statement: in words. One round is three turns to the next axis. A whole number of rounds done twice is eight
 to that number, times the common knock that many times. So a whole number of rounds, done twice, is the
 reverse up to a positive size exactly when the number leaves two on division by four: two rounds, six, ten
 and so on. Each of those is the common knock up to size, in one sense or the other. Controls sit in the
 equivalence: nought, one and three rounds, and four, are not such.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_ring_is_the_round_of_the_three_axes_six_turns_to_the_next_axis_are_eight_times_the_common_knock_twelve_the_reverse_and_a_knock_of_both_modulators_reads_as_two_rounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace APFSib.HalfOfTheReverse
open Matrix APFSib.ChainJoined APFSib.NumberAsArms APFSib.ThreeAxes APFSib.RoundsRing

/-- The common knock four times is doing nothing. -/
theorem the_common_knock_four_times_is_doing_nothing : knockBoth ^ 4 = (1 : Proc) := by
  have h2 : knockBoth ^ 2 = (-1 : Proc) := by
    rw [pow_two]; exact the_common_knock_done_twice_is_minus_the_unit
  calc knockBoth ^ 4 = (knockBoth ^ 2) ^ 2 := by rw [← pow_mul]
    _ = 1 := by rw [h2]; exact neg_one_sq

/-- A whole number of rounds, done twice, is eight to that number times the common knock that many times. -/
theorem a_whole_number_of_rounds_of_the_three_axes_done_twice_is_eight_to_that_number_times_the_common_knock_that_many_times
    (k : ℕ) :
    ((meetAndPart * (onArm₁ + knockBoth * onArm₂)) ^ 3) ^ k *
        ((meetAndPart * (onArm₁ + knockBoth * onArm₂)) ^ 3) ^ k =
      ((8 : ℝ) ^ k) • knockBoth ^ k := by
  have h6 : ((meetAndPart * (onArm₁ + knockBoth * onArm₂)) ^ 3) ^ 2 = (8 : ℝ) • knockBoth := by
    rw [← pow_mul]
    exact six_turns_to_the_next_axis_as_a_process_on_two_arms_are_eight_times_the_common_knock
  rw [← pow_add, ← two_mul, pow_mul, h6, smul_pow]

/-- Among whole rounds, those that done twice are the reverse up to a positive size are exactly two rounds
and its odd repeats. -/
theorem among_whole_rounds_of_the_three_axes_those_that_done_twice_are_the_reverse_up_to_size_are_two_rounds_and_its_odd_repeats
    (k : ℕ) :
    (∃ c : ℝ, 0 < c ∧
      ((meetAndPart * (onArm₁ + knockBoth * onArm₂)) ^ 3) ^ k *
          ((meetAndPart * (onArm₁ + knockBoth * onArm₂)) ^ 3) ^ k = (-c) • (1 : Proc)) ↔ k % 4 = 2 := by
  rw [a_whole_number_of_rounds_of_the_three_axes_done_twice_is_eight_to_that_number_times_the_common_knock_that_many_times,
    pow_eq_pow_mod k the_common_knock_four_times_is_doing_nothing]
  have h8 : (0 : ℝ) < 8 ^ k := by positivity
  have hlt : k % 4 < 4 := Nat.mod_lt k (by norm_num)
  have h2 : knockBoth ^ 2 = (-1 : Proc) := by
    rw [pow_two]; exact the_common_knock_done_twice_is_minus_the_unit
  have h3 : knockBoth ^ 3 = -knockBoth := by
    rw [pow_succ, h2]; simp
  constructor
  · rintro ⟨c, hc, h⟩
    have h00 := congrFun (congrFun h 0) 0
    generalize k % 4 = r at h00 hlt ⊢
    interval_cases r
    · simp at h00; linarith
    · simp [knockBoth] at h00; linarith
    · rfl
    · rw [h3] at h00; simp [knockBoth] at h00; linarith
  · intro hk
    rw [hk, h2]
    exact ⟨8 ^ k, h8, by rw [smul_neg, neg_smul]⟩

/-- Each of those is the common knock up to size, in one sense or the other. -/
theorem a_whole_number_of_rounds_that_done_twice_is_the_reverse_up_to_size_is_the_common_knock_up_to_size_in_one_sense_or_the_other
    (k : ℕ) (hk : k % 4 = 2) :
    ((meetAndPart * (onArm₁ + knockBoth * onArm₂)) ^ 3) ^ k = ((8 : ℝ) * (-64) ^ (k / 4)) • knockBoth := by
  have h6 : ((meetAndPart * (onArm₁ + knockBoth * onArm₂)) ^ 3) ^ 2 = (8 : ℝ) • knockBoth := by
    rw [← pow_mul]
    exact six_turns_to_the_next_axis_as_a_process_on_two_arms_are_eight_times_the_common_knock
  have h12 : ((meetAndPart * (onArm₁ + knockBoth * onArm₂)) ^ 3) ^ 4 = (-64 : ℝ) • (1 : Proc) := by
    rw [← pow_mul]
    exact twelve_turns_to_the_next_axis_as_a_process_on_two_arms_are_the_reverse_sixty_four_times
  obtain ⟨q, rfl⟩ : ∃ q, k = 4 * q + 2 := ⟨k / 4, by omega⟩
  have hq : (4 * q + 2) / 4 = q := by omega
  rw [hq, pow_add, pow_mul, h12, h6, smul_pow, one_pow, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.one_mul, mul_comm]

end APFSib.HalfOfTheReverse
