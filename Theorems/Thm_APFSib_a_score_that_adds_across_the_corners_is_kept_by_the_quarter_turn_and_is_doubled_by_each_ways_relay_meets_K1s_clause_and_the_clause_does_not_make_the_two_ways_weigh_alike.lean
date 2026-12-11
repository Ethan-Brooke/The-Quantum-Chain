/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_a_score_that_adds_across_the_corners_is_kept_by_the_quarter_turn_and_is_doubled_by_each_ways_relay_meets_K1s_clause_and_the_clause_does_not_make_the_two_ways_weigh_alike
title: A score that adds across the corners, is kept by the quarter turn and is doubled by each way's relay meets
 K1's clause, and the clause does not make the two ways weigh alike
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 20:48 Pacific: "Proceed", to this seat's stated next step, which began with the
 builder's row 276. The builder's wording of K1's clause (APFPaper5.K1.NoThreeWayTerm, his pass 337) and his theorem that
 the clause, with a thing and its opposite alike, is the parallelogram law. This seat's theorem of 20:45 that a
 score on a joint that adds across the four corners, is kept by the common quarter turn and is doubled by each
 way's relay is the first corner unit's score times the joint's weight (APFSib.RelayThm).
status: PROVED, from the files named.
statement: in words.
 1. (a_number_times_the_joints_weight_meets_K1s_clause) Any number times the joint's weight, read on the eight
    whole-number coordinates, has no three-way term.
 2. (a_number_times_the_joints_weight_scores_a_thing_and_its_opposite_alike) And it scores a thing and its
    opposite alike.
 3. (a_score_on_a_joint_that_adds_across_the_corners_is_kept_by_the_common_quarter_turn_and_is_doubled_by_each_ways_relay_meets_K1s_clause)
    A score on a joint that adds across the four corners, that the common quarter turn keeps and that each way's
    relay doubles meets K1's clause on the eight whole-number coordinates.
 4. (such_a_score_scores_a_thing_and_its_opposite_alike) It scores a thing and its opposite alike.
 5. (such_a_score_meets_the_parallelogram_law) So, by the builder's theorem, it meets the parallelogram law there.
 6. (K1s_clause_the_quarter_turn_the_corners_and_the_second_ways_relay_do_not_make_the_two_ways_weigh_alike)
    A limit. The score that weighs the first way once and the second way twice meets K1's clause, is kept by the
    common quarter turn, adds across the four corners and is doubled by the second way's relay. It is no number
    times the joint's weight.
note: items 3 to 5 take the three behaviours as hypotheses; nothing here derives them from the six inputs, and
 nothing here says that the cost on records is a score on a joint's numbers. K1's clause is the builder's
 definition and is not one of the six inputs. No lane. No claim that the transfer is forced, that the carrier gap
 is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
 Nothing here says a score is a chance.
-/
import Theorems.Thm_APFOne_under_K1s_clause_that_the_cost_has_no_three_way_term_a_score_on_joints_that_the_common_quarter_turn_keeps_meets_the_parallelogram_law_and_gives_the_share
import Theorems.Thm_APFSib_a_score_that_adds_across_the_corners_is_kept_by_the_quarter_turn_and_is_doubled_by_the_relay_is_the_units_score_times_the_weight_with_no_table_no_law_and_no_tally_asked

set_option autoImplicit false

namespace APFSib.RelayClauseThm

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFSib.Score APFPaper5.K1

/-- **Any number times the joint's weight has no three-way term.** -/
theorem a_number_times_the_joints_weight_meets_K1s_clause (k : ℝ) :
    NoThreeWayTerm (fun v : Fin 8 → ℤ => k * ((jweight (ofCoords8 v) : ℤ) : ℝ)) := by
  intro a b c
  simp only [jweight, weight, ofCoords8, Pi.add_apply]
  push_cast
  ring

/-- **Any number times the joint's weight scores a thing and its opposite alike.** -/
theorem a_number_times_the_joints_weight_scores_a_thing_and_its_opposite_alike (k : ℝ) (v : Fin 8 → ℤ) :
    k * ((jweight (ofCoords8 (-v)) : ℤ) : ℝ) = k * ((jweight (ofCoords8 v) : ℤ) : ℝ) := by
  simp only [jweight, weight, ofCoords8, Pi.neg_apply]
  push_cast
  ring

/-- **A score on a joint that adds across the four corners, that the common quarter turn keeps and that each
way's relay doubles meets K1's clause.** -/
theorem a_score_on_a_joint_that_adds_across_the_corners_is_kept_by_the_common_quarter_turn_and_is_doubled_by_each_ways_relay_meets_K1s_clause
    (Q : Joint2 → ℝ)
    (hA : ∀ J : Joint2, Q J = Q (partOn true J.1, ⟨0, 0, 0, 0⟩) + Q (partOn false J.1, ⟨0, 0, 0, 0⟩) +
      Q (⟨0, 0, 0, 0⟩, partOn true J.2) + Q (⟨0, 0, 0, 0⟩, partOn false J.2))
    (hT : ∀ J : Joint2, Q (jquarter J) = Q J)
    (hR2 : ∀ J : Joint2, Q (relay J.1, relay J.2) = 2 * Q J)
    (hR1 : ∀ J : Joint2, Q (swapJ (relay (swapJ J).1, relay (swapJ J).2)) = 2 * Q J) :
    NoThreeWayTerm (fun v : Fin 8 → ℤ => Q (ofCoords8 v)) := by
  have e : (fun v : Fin 8 → ℤ => Q (ofCoords8 v)) =
      fun v => Q (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) * ((jweight (ofCoords8 v) : ℤ) : ℝ) :=
    funext fun v =>
      APFSib.RelayThm.a_score_on_a_joint_that_adds_across_the_corners_is_kept_by_the_common_quarter_turn_and_is_doubled_by_each_ways_relay_is_the_corner_units_score_times_the_joints_weight
        Q hA hT hR2 hR1 (ofCoords8 v)
  rw [e]
  exact a_number_times_the_joints_weight_meets_K1s_clause _

/-- **Such a score scores a thing and its opposite alike.** -/
theorem such_a_score_scores_a_thing_and_its_opposite_alike
    (Q : Joint2 → ℝ)
    (hA : ∀ J : Joint2, Q J = Q (partOn true J.1, ⟨0, 0, 0, 0⟩) + Q (partOn false J.1, ⟨0, 0, 0, 0⟩) +
      Q (⟨0, 0, 0, 0⟩, partOn true J.2) + Q (⟨0, 0, 0, 0⟩, partOn false J.2))
    (hT : ∀ J : Joint2, Q (jquarter J) = Q J)
    (hR2 : ∀ J : Joint2, Q (relay J.1, relay J.2) = 2 * Q J)
    (hR1 : ∀ J : Joint2, Q (swapJ (relay (swapJ J).1, relay (swapJ J).2)) = 2 * Q J) (v : Fin 8 → ℤ) :
    Q (ofCoords8 (-v)) = Q (ofCoords8 v) := by
  have h :=
    APFSib.RelayThm.a_score_on_a_joint_that_adds_across_the_corners_is_kept_by_the_common_quarter_turn_and_is_doubled_by_each_ways_relay_is_the_corner_units_score_times_the_joints_weight
      Q hA hT hR2 hR1
  rw [h (ofCoords8 (-v)), h (ofCoords8 v)]
  exact a_number_times_the_joints_weight_scores_a_thing_and_its_opposite_alike _ v

/-- **So such a score meets the parallelogram law on the eight whole-number coordinates.** -/
theorem such_a_score_meets_the_parallelogram_law
    (Q : Joint2 → ℝ)
    (hA : ∀ J : Joint2, Q J = Q (partOn true J.1, ⟨0, 0, 0, 0⟩) + Q (partOn false J.1, ⟨0, 0, 0, 0⟩) +
      Q (⟨0, 0, 0, 0⟩, partOn true J.2) + Q (⟨0, 0, 0, 0⟩, partOn false J.2))
    (hT : ∀ J : Joint2, Q (jquarter J) = Q J)
    (hR2 : ∀ J : Joint2, Q (relay J.1, relay J.2) = 2 * Q J)
    (hR1 : ∀ J : Joint2, Q (swapJ (relay (swapJ J).1, relay (swapJ J).2)) = 2 * Q J) (a b : Fin 8 → ℤ) :
    Q (ofCoords8 (a + b)) + Q (ofCoords8 (a - b)) = 2 * Q (ofCoords8 a) + 2 * Q (ofCoords8 b) :=
  (APFOne.K1ClauseThm.K1s_clause_with_a_thing_and_its_opposite_alike_is_the_parallelogram_law
    (fun v : Fin 8 → ℤ => Q (ofCoords8 v))).mp
    ⟨a_score_on_a_joint_that_adds_across_the_corners_is_kept_by_the_common_quarter_turn_and_is_doubled_by_each_ways_relay_meets_K1s_clause
        Q hA hT hR2 hR1,
      such_a_score_scores_a_thing_and_its_opposite_alike Q hA hT hR2 hR1⟩ a b

/-- **A limit: K1's clause, the quarter turn, the corners and the second way's relay do not make the two ways
weigh alike.** -/
theorem K1s_clause_the_quarter_turn_the_corners_and_the_second_ways_relay_do_not_make_the_two_ways_weigh_alike :
    ∃ Q : Joint2 → ℝ,
      NoThreeWayTerm (fun v : Fin 8 → ℤ => Q (ofCoords8 v)) ∧
      (∀ J : Joint2, Q (jquarter J) = Q J) ∧
      (∀ J : Joint2, Q J = Q (partOn true J.1, ⟨0, 0, 0, 0⟩) + Q (partOn false J.1, ⟨0, 0, 0, 0⟩) +
        Q (⟨0, 0, 0, 0⟩, partOn true J.2) + Q (⟨0, 0, 0, 0⟩, partOn false J.2)) ∧
      (∀ J : Joint2, Q (relay J.1, relay J.2) = 2 * Q J) ∧
      ¬ ∃ k : ℝ, ∀ J : Joint2, Q J = k * ((jweight J : ℤ) : ℝ) := by
  refine ⟨fun J => ((weight J.1 : ℤ) : ℝ) + 2 * ((weight J.2 : ℤ) : ℝ), ?_, fun J => ?_, fun J => ?_,
    fun J => ?_, ?_⟩
  · intro a b c
    simp only [weight, ofCoords8, Pi.add_apply]
    push_cast
    ring
  · simp only [jquarter, quarter, weight]
    push_cast
    ring
  · obtain ⟨⟨r, x, y, z⟩, ⟨r', x', y', z'⟩⟩ := J
    simp only [partOn, weight]
    push_cast
    ring
  · simp only [relay, weight]
    push_cast
    ring
  · rintro ⟨k, hk⟩
    have h1 := hk (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
    have h2 := hk (⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩)
    simp only [jweight, weight] at h1 h2
    norm_num at h1 h2
    linarith

end APFSib.RelayClauseThm
