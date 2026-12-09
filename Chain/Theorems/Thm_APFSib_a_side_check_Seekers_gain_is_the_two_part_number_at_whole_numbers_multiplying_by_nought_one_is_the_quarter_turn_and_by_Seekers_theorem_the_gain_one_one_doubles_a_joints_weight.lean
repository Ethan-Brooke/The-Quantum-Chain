/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_a_side_check_Seekers_gain_is_the_two_part_number_at_whole_numbers_multiplying_by_nought_one_is_the_quarter_turn_and_by_Seekers_theorem_the_gain_one_one_doubles_a_joints_weight
title: A side check. Seeker's gain is the two-part number at whole numbers. Multiplying by the gain (0, 1) is
 the quarter turn. Seeker's weight of a gain is the sum of squares, so a count with the chain's four conditions
 scores a gain at the unit's score times that weight. And by Seeker's own theorem, in the world of record the
 gain (0, 1) keeps a joint's weight and the gain (1, 1) doubles it.
inputs_revision: 2026-11-28.1. FOUNDATION_INPUTS is not consumed. No declared form is used.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author's word of 2026-12-03, 11:00 Pacific: "import seekers relevant work to this
 tree". Seeker's TwistedExchange (APFOne.TwistedExchange: Gain, mul, normSq, weight_scaled) and CornerScalar,
 copied unchanged into this seat's tree as the side library SeekerSide. This seat's chain statement of 09:42.
status: PROVED. A SIDE CHECK: THIS FILE IMPORTS SEEKER'S PINNED LIBRARY. Under the gate policy of record 96 that
 library is for side-tree checks only and is never imported by the master tree or the spine. So this file is
 for this seat's tree alone until the author says otherwise. The last theorem is Seeker's weight_scaled at two
 gains, and is about the SUPPLIED world of record.
statement: in words.
 1. Seeker's multiplication by the gain (0, 1) is the quarter turn of a two-part number.
 2. Seeker's weight of a gain, read as a real number, is the sum of the squares of its two parts.
 3. A count with the chain's four conditions scores a whole-number gain at the unit's score times Seeker's
    weight of it.
 4. By Seeker's theorem, the gain (0, 1) keeps the weight of a joint, and the gain (1, 1) doubles it.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import TwistedExchange
import Theorems.Thm_APFSib_the_chain_as_one_statement_a_knock_turns_the_modulators_outputs_a_quarter_a_count_of_pairs_the_turn_keeps_is_the_weight_and_the_turn_is_a_central_square_root_of_minus_one

set_option autoImplicit false

namespace APFSib.SeekerJoin

open APFOne.TwistedExchange

/-- **Seeker's multiplication by the gain (0, 1) is the quarter turn of a two-part number.** -/
theorem Seekers_multiplication_by_the_gain_nought_one_is_the_quarter_turn (u : Gain) :
    mul (0, 1) u = (-u.2, u.1) := by
  simp [mul]

/-- **Seeker's weight of a gain, read as a real number, is the sum of the squares of its two parts.** -/
theorem Seekers_weight_of_a_gain_is_the_sum_of_the_squares_of_its_two_parts (u : Gain) :
    ((normSq u : ℤ) : ℝ) = (u.1 : ℝ) * (u.1 : ℝ) + (u.2 : ℝ) * (u.2 : ℝ) := by
  simp only [normSq]
  push_cast
  ring

/-- **A count with the chain's four conditions scores a whole-number gain at the unit's score times Seeker's
weight of it.** -/
theorem a_count_with_the_chains_four_conditions_scores_a_gain_at_the_units_score_times_Seekers_weight
    (S : ℝ × ℝ → ℝ)
    (pairs_only : ∀ a b c : ℝ × ℝ,
      S (a + b + c) + S a + S b + S c = S (a + b) + S (a + c) + S (b + c))
    (the_turn_keeps_the_count : ∀ z : ℝ × ℝ, S (-z.2, z.1) = S z)
    (not_below_nought : ∀ z, 0 ≤ S z)
    (scaling_down_scores_no_more : ∀ (t : ℝ) (z : ℝ × ℝ), 0 ≤ t → t ≤ 1 → S (t • z) ≤ S z)
    (u : Gain) : S ((u.1 : ℝ), (u.2 : ℝ)) = S (1, 0) * ((normSq u : ℤ) : ℝ) := by
  rw [Seekers_weight_of_a_gain_is_the_sum_of_the_squares_of_its_two_parts]
  exact APFSib.Chain.a_count_of_pairs_only_that_the_quarter_turn_keeps_never_below_nought_and_not_raised_by_scaling_down_is_the_weight
    S pairs_only the_turn_keeps_the_count not_below_nought scaling_down_scores_no_more _ _

/-- **By Seeker's theorem, the gain (0, 1) keeps the weight of a joint, and the gain (1, 1) doubles it.** Of
the world of record's joints. -/
theorem by_Seekers_theorem_the_gain_nought_one_keeps_a_joints_weight_and_the_gain_one_one_doubles_it
    (j : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWays.jweight (APFOne.CornerScalar.joint (0, 1) j) = APFPaper6.TwoWays.jweight j ∧
    APFPaper6.TwoWays.jweight (APFOne.CornerScalar.joint (1, 1) j) = 2 * APFPaper6.TwoWays.jweight j := by
  constructor
  · have h := weight_scaled (0, 1) j
    have e : normSq ((0, 1) : Gain) = 1 := by norm_num [normSq]
    rw [e, one_mul] at h
    exact h
  · have h := weight_scaled (1, 1) j
    have e : normSq ((1, 1) : Gain) = 2 := by norm_num [normSq]
    rw [e] at h
    exact h

end APFSib.SeekerJoin
