/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 338, 2026-12-02; not gated, not reviewed)
name: APFOne_the_joints_weight_adds_across_the_corners_is_kept_by_the_common_quarter_turn_and_is_doubled_by_each_ways_relay_at_a_place_so_the_scores_with_these_four_are_its_multiples
title: The joint's weight adds across the corners, is kept by the common quarter turn and is doubled by each way's
 relay at a place, so the scores with these four are its multiples
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's MSG_388 (2026-12-02 08:37 Pacific), section 1: "please make the joint's weight
 under both relays a row of yours. It closes a limit I wrote in the note of row 277, that I had typed it for one
 way only." This seat's reading of her rows 272 to 279 (2026-12-02 08:20), point 2, and its scratch check there.
 Sib's row 277 (APFSib.RelayThm): its item 5 (one way's weight) and its item 7, whose four hypotheses on a joint
 are the four said here of the joint's weight. The world's relay of a way's number (APFPaper6.MarkWorld.relay),
 its parts on a heading (partOn), the joint's common quarter turn (APFPaper6.TwoWays.jquarter), its weight
 (jweight) and the exchange of the two ways (APFPaper6.TwoWaysGrid.swapJ).
status: PROVED, from the files named. Nothing new is ruled or assumed.
statement: in words. A joint here is two ways' numbers at a place, with whole parts.
 1. (the_joints_weight_adds_across_the_four_corners) The joint's weight is the sum of the weights of its four
    corner parts.
 2. (the_joints_weight_is_kept_by_the_common_quarter_turn) The common quarter turn keeps the joint's weight.
 3. (the_joints_weight_is_doubled_by_the_second_ways_relay_at_a_place) The second way's relay, done on both of
    the joint's numbers at one place, doubles the joint's weight.
 4. (the_joints_weight_is_doubled_by_the_first_ways_relay_at_a_place) So does the first way's, done through the
    exchange of the two ways.
 5. (the_joints_weight_meets_the_four_conditions_of_row_277_on_a_joint) Items 1 to 4 together: the joint's weight
    meets each of the four hypotheses of row 277's item 7.
 6. (the_corner_unit_weighs_one) The first corner unit weighs one.
 7. (a_score_on_a_joint_meets_the_four_conditions_exactly_when_it_is_a_multiple_of_the_joints_weight) A real
    score on joints meets the four exactly when it is one number times the joint's weight. The number is the
    score of the first corner unit.
 8. (the_score_with_the_four_and_one_at_the_corner_unit_is_the_joints_weight) Among such scores,
    the one that gives the corner unit one is the joint's weight, and no other.
note: What it shows. Row 277 typed the weight's three behaviours for one way's number (its item 5) and derived,
 on a joint, that a score with the four behaviours is a multiple of the weight (its item 7). This row types the
 four for the joint's weight at a place, so item 7 has an instance and its class of scores is exactly the
 multiples of the joint's weight. It is the converse of item 7 read at a place, and it closes the limit Sib named.
 Pass 239 typed the relay for one way's number and the ticks for fields summed over places through links; it is
 not used here. What it does not show. That the cost on records is a score on a joint's numbers at all. That it
 adds across the corners, that the common quarter turn keeps it, or that a relay doubles it: those stay as row
 277's L1 table rows set them. Nothing here says a score or a share is a probability. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5,
 or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_a_score_that_adds_across_the_corners_is_kept_by_the_quarter_turn_and_is_doubled_by_the_relay_is_the_units_score_times_the_weight_with_no_table_no_law_and_no_tally_asked

set_option autoImplicit false

namespace APFOne.JointRelayThm

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.TwoWays APFPaper6.TwoWaysGrid

/-- **The joint's weight adds across the four corners.** -/
theorem the_joints_weight_adds_across_the_four_corners (J : Joint2) :
    (jweight J : ℝ) = (jweight (partOn true J.1, ⟨0, 0, 0, 0⟩) : ℝ) +
      (jweight (partOn false J.1, ⟨0, 0, 0, 0⟩) : ℝ) + (jweight (⟨0, 0, 0, 0⟩, partOn true J.2) : ℝ) +
      (jweight (⟨0, 0, 0, 0⟩, partOn false J.2) : ℝ) := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  simp only [jweight, partOn, weight]
  push_cast
  ring

/-- **The common quarter turn keeps the joint's weight.** -/
theorem the_joints_weight_is_kept_by_the_common_quarter_turn (J : Joint2) :
    (jweight (jquarter J) : ℝ) = (jweight J : ℝ) := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  simp only [jweight, jquarter, quarter, weight]
  push_cast
  ring

/-- **The second way's relay at a place doubles the joint's weight.** -/
theorem the_joints_weight_is_doubled_by_the_second_ways_relay_at_a_place (J : Joint2) :
    (jweight (relay J.1, relay J.2) : ℝ) = 2 * (jweight J : ℝ) := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  simp only [jweight, relay, weight]
  push_cast
  ring

/-- **The first way's relay at a place, done through the exchange of the two ways, doubles the joint's
weight.** -/
theorem the_joints_weight_is_doubled_by_the_first_ways_relay_at_a_place (J : Joint2) :
    (jweight (swapJ (relay (swapJ J).1, relay (swapJ J).2)) : ℝ) = 2 * (jweight J : ℝ) := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  simp only [jweight, relay, weight, swapJ]
  push_cast
  ring

/-- **The joint's weight meets the four hypotheses of row 277's item 7.** -/
theorem the_joints_weight_meets_the_four_conditions_of_row_277_on_a_joint :
    (∀ J : Joint2, (jweight J : ℝ) = (jweight (partOn true J.1, ⟨0, 0, 0, 0⟩) : ℝ) +
      (jweight (partOn false J.1, ⟨0, 0, 0, 0⟩) : ℝ) + (jweight (⟨0, 0, 0, 0⟩, partOn true J.2) : ℝ) +
      (jweight (⟨0, 0, 0, 0⟩, partOn false J.2) : ℝ)) ∧
    (∀ J : Joint2, (jweight (jquarter J) : ℝ) = (jweight J : ℝ)) ∧
    (∀ J : Joint2, (jweight (relay J.1, relay J.2) : ℝ) = 2 * (jweight J : ℝ)) ∧
    (∀ J : Joint2, (jweight (swapJ (relay (swapJ J).1, relay (swapJ J).2)) : ℝ) = 2 * (jweight J : ℝ)) :=
  ⟨the_joints_weight_adds_across_the_four_corners, the_joints_weight_is_kept_by_the_common_quarter_turn,
    the_joints_weight_is_doubled_by_the_second_ways_relay_at_a_place,
    the_joints_weight_is_doubled_by_the_first_ways_relay_at_a_place⟩

/-- **The first corner unit weighs one.** -/
theorem the_corner_unit_weighs_one : (jweight (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) : ℝ) = 1 := by
  simp only [jweight, weight]
  norm_num

/-- **A score on joints meets the four exactly when it is one number times the joint's weight, the number being
the score of the first corner unit.** -/
theorem a_score_on_a_joint_meets_the_four_conditions_exactly_when_it_is_a_multiple_of_the_joints_weight
    (Q : Joint2 → ℝ) :
    ((∀ J : Joint2, Q J = Q (partOn true J.1, ⟨0, 0, 0, 0⟩) + Q (partOn false J.1, ⟨0, 0, 0, 0⟩) +
        Q (⟨0, 0, 0, 0⟩, partOn true J.2) + Q (⟨0, 0, 0, 0⟩, partOn false J.2)) ∧
      (∀ J : Joint2, Q (jquarter J) = Q J) ∧
      (∀ J : Joint2, Q (relay J.1, relay J.2) = 2 * Q J) ∧
      (∀ J : Joint2, Q (swapJ (relay (swapJ J).1, relay (swapJ J).2)) = 2 * Q J)) ↔
    ∀ J : Joint2, Q J = Q (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) * (jweight J : ℝ) := by
  constructor
  · rintro ⟨hA, hT, hR2, hR1⟩ J
    exact APFSib.RelayThm.a_score_on_a_joint_that_adds_across_the_corners_is_kept_by_the_common_quarter_turn_and_is_doubled_by_each_ways_relay_is_the_corner_units_score_times_the_joints_weight
      Q hA hT hR2 hR1 J
  · intro hQ
    obtain ⟨wA, wT, wR2, wR1⟩ := the_joints_weight_meets_the_four_conditions_of_row_277_on_a_joint
    refine ⟨fun J => ?_, fun J => ?_, fun J => ?_, fun J => ?_⟩
    · rw [hQ J, hQ (partOn true J.1, ⟨0, 0, 0, 0⟩), hQ (partOn false J.1, ⟨0, 0, 0, 0⟩),
        hQ (⟨0, 0, 0, 0⟩, partOn true J.2), hQ (⟨0, 0, 0, 0⟩, partOn false J.2), wA J]
      ring
    · rw [hQ (jquarter J), hQ J, wT J]
    · rw [hQ (relay J.1, relay J.2), hQ J, wR2 J]
      ring
    · rw [hQ (swapJ (relay (swapJ J).1, relay (swapJ J).2)), hQ J, wR1 J]
      ring

/-- **Among such scores, the one that gives the first corner unit one is the joint's weight, and no other.** -/
theorem the_score_with_the_four_and_one_at_the_corner_unit_is_the_joints_weight (Q : Joint2 → ℝ) :
    (((∀ J : Joint2, Q J = Q (partOn true J.1, ⟨0, 0, 0, 0⟩) + Q (partOn false J.1, ⟨0, 0, 0, 0⟩) +
        Q (⟨0, 0, 0, 0⟩, partOn true J.2) + Q (⟨0, 0, 0, 0⟩, partOn false J.2)) ∧
      (∀ J : Joint2, Q (jquarter J) = Q J) ∧
      (∀ J : Joint2, Q (relay J.1, relay J.2) = 2 * Q J) ∧
      (∀ J : Joint2, Q (swapJ (relay (swapJ J).1, relay (swapJ J).2)) = 2 * Q J)) ∧
      Q (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) = 1) ↔
    ∀ J : Joint2, Q J = (jweight J : ℝ) := by
  constructor
  · rintro ⟨h4, h1⟩ J
    rw [(a_score_on_a_joint_meets_the_four_conditions_exactly_when_it_is_a_multiple_of_the_joints_weight Q).1
      h4 J, h1, one_mul]
  · intro hQ
    have hm : ∀ J : Joint2, Q J = Q (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) * (jweight J : ℝ) := by
      intro J
      rw [hQ J, hQ (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩), the_corner_unit_weighs_one, one_mul]
    refine ⟨(a_score_on_a_joint_meets_the_four_conditions_exactly_when_it_is_a_multiple_of_the_joints_weight
      Q).2 hm, ?_⟩
    rw [hQ, the_corner_unit_weighs_one]

end APFOne.JointRelayThm
