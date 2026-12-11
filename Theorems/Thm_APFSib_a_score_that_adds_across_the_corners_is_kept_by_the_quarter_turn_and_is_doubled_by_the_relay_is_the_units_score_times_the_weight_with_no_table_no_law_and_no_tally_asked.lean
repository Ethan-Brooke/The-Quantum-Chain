/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_a_score_that_adds_across_the_corners_is_kept_by_the_quarter_turn_and_is_doubled_by_the_relay_is_the_units_score_times_the_weight_with_no_table_no_law_and_no_tally_asked
title: A score that adds across the corners, is kept by the quarter turn and is doubled by the relay is the
 unit's score times the weight, with no table, no law and no tally asked
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 20:28 Pacific: "Derive the 4 open items for the transfer". The four are those of
 this seat's reply before it: a joint holds a tally; no three-way term, with a thing and its opposite alike; a
 way and its opposite cancel; the two conditions of size. The world's own relay of a way's number
 (APFPaper6.MarkWorld.relay, "the number as laid along the next axis"), its quarter turn (APFSib.Links.iTurn),
 its parts on a heading (partOn) and the exchange of the two ways of a joint (APFPaper6.TwoWaysGrid.swapJ).
 The builder's row 271 (the law on whole coordinates gives a symmetric table) and his pass 239 (the relay of a
 number weighs twice the number). This seat's rows 272 and 275.
status: PROVED, from the files named. It derives, from three conditions on a score of whole numbers, what rows
 267 to 275 took as given: the table that adds, its symmetry, the parallelogram law, no three-way term, a thing
 and its opposite alike. The three conditions are not derived from the six inputs. The first two are ruled in
 part and typed on records; the third, that the relay doubles the score, is new and is not ruled.
statement: in words. A score here is any real number given to a way's number, or to a joint, whose parts are
 whole.
 1. (score_of_nought to quarter_on_the_first_side) Helpers. A score that adds across the two sides scores
    nought as nought. If the relay doubles it, the second side scores as the first. If the quarter turn keeps
    it, a side's number turned a quarter scores as it did.
 2. Such a score meets the parallelogram law on a side's two whole parts.
 3. So it is the unit's score times the weight of the way's number. No table and no law is asked.
 4. If a quarter turn keeps every share of a score that is never below nought and not nought at the unit, it
    keeps the score. If the relay keeps every share of such a score, it doubles it. So item 3 holds with
    "keeps every share" in place of "keeps" and "doubles".
 5. The weight itself adds across the sides, is kept by the quarter turn and is doubled by the relay.
 6. The relay cannot be dropped. The sum of the sizes of the four parts adds across the sides, is kept by the
    quarter turn and is never below nought; the relay does not double it and it is not the weight.
 7. On a joint. A score that adds across the four corners, that the common quarter turn keeps, and that each
    way's relay doubles, is the first corner unit's score times the joint's weight.
 8. So it is the hinge's form of the table that has that number on the diagonal and nought off it, and where
    that number is not nought the table's shares are the world's weights; for the one world, at every s0
    whose carriers share a parity, the far end as ruled gives them by the trace rule.
 9. A table that scores every joint with itself k times its weight has its two entries at each pair of places
    adding to 2k on the diagonal and to nought off it.
 10. On the span. A score on the eight real parts that meets the law there, is never below nought and is not
    raised by scaling down, and that on whole joints adds across the corners, is kept by the common quarter
    turn and is doubled by each way's relay, is the corner unit's score times the sum of the squares of the
    eight parts. Where that number is not nought its shares are the world's weights, read and held, and for
    the one world the far end as ruled gives them by the trace rule.
note: What it shows. The relay is the world's own crossing: it sends the two sides A and B to A + iB and
 A - iB. That it doubles a score which adds across the sides is the parallelogram law, said of a step of the
 world. So the table that adds is not a separate thing to carry: it follows from three ways the score behaves
 under the world's own operations. What it does not show. That a score is said of a way's number at all. That
 it adds across the corners, that the quarter turn keeps it, or that the relay doubles it: none is derived
 from the six. And on the span the law and the two conditions of size are still asked (item 10). Nothing here
 says a score or a share is a probability. No lane. No claim that the transfer is forced, that the carrier gap
 is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFPaper6_MarkAndMaking
import Definitions.Def_APFPaper6_TwoWaysOnTheGrid
import Theorems.Thm_APFSib_the_grids_tick_read_through_quarter_turn_links_carries_a_quarter_turn_made_place_by_place_and_no_tick_through_links_carries_a_side_exchange
import Theorems.Thm_APFSib_a_score_on_eight_real_parts_that_meets_the_parallelogram_law_never_below_nought_and_not_raised_by_scaling_down_is_one_tables_so_with_the_tally_its_shares_are_the_worlds_weights

set_option autoImplicit false

namespace APFSib.RelayThm

section OneWay

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFSib.Links

theorem score_of_nought (Q : Num4 → ℝ) (hA : ∀ q, Q q = Q (partOn true q) + Q (partOn false q)) :
    Q ⟨0, 0, 0, 0⟩ = 0 := by
  have h : Q ⟨0, 0, 0, 0⟩ = Q ⟨0, 0, 0, 0⟩ + Q ⟨0, 0, 0, 0⟩ := hA ⟨0, 0, 0, 0⟩
  linarith

theorem sides (Q : Num4 → ℝ) (hA : ∀ q, Q q = Q (partOn true q) + Q (partOn false q)) (r x y z : ℤ) :
    Q ⟨r, x, y, z⟩ = Q ⟨r, x, 0, 0⟩ + Q ⟨0, 0, y, z⟩ :=
  hA ⟨r, x, y, z⟩

theorem the_second_side_scores_as_the_first (Q : Num4 → ℝ)
    (hA : ∀ q, Q q = Q (partOn true q) + Q (partOn false q)) (hR : ∀ q, Q (relay q) = 2 * Q q) (r x : ℤ) :
    Q ⟨0, 0, r, x⟩ = Q ⟨r, x, 0, 0⟩ := by
  have h := hR ⟨r, x, 0, 0⟩
  have e : relay ⟨r, x, 0, 0⟩ = ⟨r, x, r, x⟩ := by
    unfold relay
    ext <;> dsimp only <;> ring
  rw [e, sides Q hA r x r x] at h
  linarith

theorem quarter_on_the_first_side (Q : Num4 → ℝ) (hT : ∀ q, Q (iTurn q) = Q q) (r x : ℤ) :
    Q ⟨-x, r, 0, 0⟩ = Q ⟨r, x, 0, 0⟩ := by
  have h := hT ⟨r, x, 0, 0⟩
  have e : iTurn ⟨r, x, 0, 0⟩ = ⟨-x, r, 0, 0⟩ := by
    rw [iTurn_apply]
    ext <;> dsimp only
    ring
  rw [e] at h
  exact h

/-- **Such a score meets the parallelogram law on a side's two whole parts.** -/
theorem a_score_that_adds_across_the_sides_is_kept_by_the_quarter_turn_and_is_doubled_by_the_relay_meets_the_parallelogram_law_on_a_side
    (Q : Num4 → ℝ) (hA : ∀ q, Q q = Q (partOn true q) + Q (partOn false q))
    (hT : ∀ q, Q (iTurn q) = Q q) (hR : ∀ q, Q (relay q) = 2 * Q q) (a b c d : ℤ) :
    Q ⟨a + c, b + d, 0, 0⟩ + Q ⟨a - c, b - d, 0, 0⟩ = 2 * Q ⟨a, b, 0, 0⟩ + 2 * Q ⟨c, d, 0, 0⟩ := by
  have h := hR ⟨a, b, d, -c⟩
  have e : relay ⟨a, b, d, -c⟩ = ⟨a + c, b + d, a - c, b - d⟩ := by
    unfold relay
    ext <;> dsimp only <;> ring
  rw [e, sides Q hA (a + c) (b + d) (a - c) (b - d), the_second_side_scores_as_the_first Q hA hR (a - c) (b - d),
    sides Q hA a b d (-c), the_second_side_scores_as_the_first Q hA hR d (-c)] at h
  have h2 := quarter_on_the_first_side Q hT d (-c)
  have e2 : (⟨-(-c), d, 0, 0⟩ : Num4) = ⟨c, d, 0, 0⟩ := by rw [neg_neg]
  rw [e2] at h2
  linarith

/-- **So it is the unit's score times the weight of the way's number.** -/
theorem a_score_that_adds_across_the_sides_is_kept_by_the_quarter_turn_and_is_doubled_by_the_relay_is_the_units_score_times_the_weight
    (Q : Num4 → ℝ) (hA : ∀ q, Q q = Q (partOn true q) + Q (partOn false q))
    (hT : ∀ q, Q (iTurn q) = Q q) (hR : ∀ q, Q (relay q) = 2 * Q q) (q : Num4) :
    Q q = Q ⟨1, 0, 0, 0⟩ * (weight q : ℝ) := by
  obtain ⟨G, hsym, hG⟩ :=
    APFOne.ParallelogramThm.the_parallelogram_law_on_coordinates_gives_a_symmetric_table
      (fun v : Fin 2 → ℤ => Q ⟨v 0, v 1, 0, 0⟩)
      (fun u v =>
        a_score_that_adds_across_the_sides_is_kept_by_the_quarter_turn_and_is_doubled_by_the_relay_meets_the_parallelogram_law_on_a_side
          Q hA hT hR (u 0) (u 1) (v 0) (v 1))
  have hf : ∀ a b : ℤ, Q ⟨a, b, 0, 0⟩ =
      (a : ℝ) * G 0 0 * a + (a : ℝ) * G 0 1 * b + (b : ℝ) * G 1 0 * a + (b : ℝ) * G 1 1 * b := by
    intro a b
    have h := hG ![a, b]
    simp [Fin.sum_univ_two] at h
    linear_combination h
  have h10 := hf 1 0
  have h01 := hf 0 1
  have h11 := hf 1 1
  have hm := hf (-1) 1
  have r1 := quarter_on_the_first_side Q hT 1 0
  have r2 := quarter_on_the_first_side Q hT 1 1
  have e0 : (⟨-0, 1, 0, 0⟩ : Num4) = ⟨0, 1, 0, 0⟩ := by rw [neg_zero]
  rw [e0] at r1
  have s := hsym 0 1
  push_cast at h10 h01 h11 hm
  have g11 : G 1 1 = G 0 0 := by linarith
  have g01 : G 0 1 = 0 := by linarith
  have g10 : G 1 0 = 0 := by linarith
  have hu : Q ⟨1, 0, 0, 0⟩ = G 0 0 := by linarith
  obtain ⟨r, x, y, z⟩ := q
  rw [sides Q hA r x y z, the_second_side_scores_as_the_first Q hA hR y z, hf r x, hf y z, g11, g01, g10, hu]
  simp only [weight]
  push_cast
  ring

/-- **A quarter turn that keeps every share of a score never below nought, not nought at the unit, keeps the
score.** -/
theorem a_quarter_turn_that_keeps_every_share_of_a_score_never_below_nought_keeps_the_score
    (Q : Num4 → ℝ) (hN : ∀ q, 0 ≤ Q q) (hU : Q ⟨1, 0, 0, 0⟩ ≠ 0) (mu : ℝ)
    (hK : ∀ q, Q (iTurn q) = mu * Q q) : mu = 1 := by
  have t1 := hK ⟨1, 0, 0, 0⟩
  have t2 := hK ⟨0, 1, 0, 0⟩
  have t3 := hK ⟨-1, 0, 0, 0⟩
  have t4 := hK ⟨0, -1, 0, 0⟩
  have e1 : iTurn ⟨1, 0, 0, 0⟩ = ⟨0, 1, 0, 0⟩ := by
    rw [iTurn_apply]
    ext <;> dsimp only <;> ring
  have e2 : iTurn ⟨0, 1, 0, 0⟩ = ⟨-1, 0, 0, 0⟩ := by
    rw [iTurn_apply]
    ext <;> dsimp only
    ring
  have e3 : iTurn ⟨-1, 0, 0, 0⟩ = ⟨0, -1, 0, 0⟩ := by
    rw [iTurn_apply]
    ext <;> dsimp only <;> ring
  have e4 : iTurn ⟨0, -1, 0, 0⟩ = ⟨1, 0, 0, 0⟩ := by
    rw [iTurn_apply]
    ext <;> dsimp only <;> ring
  rw [e1] at t1
  rw [e2] at t2
  rw [e3] at t3
  rw [e4] at t4
  have hpos : 0 < Q ⟨1, 0, 0, 0⟩ := lt_of_le_of_ne (hN _) (Ne.symm hU)
  have hmu0 : 0 ≤ mu := by
    by_contra hneg
    have hlt : mu < 0 := not_le.mp hneg
    have h1 : mu * Q ⟨1, 0, 0, 0⟩ < 0 := mul_neg_of_neg_of_pos hlt hpos
    have h2 := hN ⟨0, 1, 0, 0⟩
    linarith
  have h4 : Q ⟨1, 0, 0, 0⟩ = mu ^ 4 * Q ⟨1, 0, 0, 0⟩ := by
    linear_combination t4 + mu * t3 + mu ^ 2 * t2 + mu ^ 3 * t1
  have h5 : mu ^ 4 = 1 := by
    have h6 : (mu ^ 4 - 1) * Q ⟨1, 0, 0, 0⟩ = 0 := by linear_combination -h4
    rcases mul_eq_zero.mp h6 with h | h
    · linarith
    · exact absurd h hU
  have h7 : (mu ^ 2 - 1) * (mu ^ 2 + 1) = 0 := by linear_combination h5
  have h8 : mu ^ 2 = 1 := by
    rcases mul_eq_zero.mp h7 with h | h
    · linarith
    · nlinarith [sq_nonneg mu]
  have h9 : (mu - 1) * (mu + 1) = 0 := by linear_combination h8
  rcases mul_eq_zero.mp h9 with h | h
  · linarith
  · linarith

/-- **A relay that keeps every share of such a score doubles it.** -/
theorem a_relay_that_keeps_every_share_of_a_score_never_below_nought_doubles_the_score
    (Q : Num4 → ℝ) (hA : ∀ q, Q q = Q (partOn true q) + Q (partOn false q))
    (hT : ∀ q, Q (iTurn q) = Q q) (hN : ∀ q, 0 ≤ Q q) (hU : Q ⟨1, 0, 0, 0⟩ ≠ 0) (lam : ℝ)
    (hL : ∀ q, Q (relay q) = lam * Q q) : lam = 2 := by
  have a1 := hL ⟨1, 0, 0, 0⟩
  have a2 := hL ⟨0, 0, 1, 0⟩
  have e1 : relay ⟨1, 0, 0, 0⟩ = ⟨1, 0, 1, 0⟩ := by
    unfold relay
    ext <;> dsimp only <;> ring
  have e2 : relay ⟨0, 0, 1, 0⟩ = ⟨0, 1, 0, -1⟩ := by
    unfold relay
    ext <;> dsimp only <;> ring
  rw [e1, sides Q hA 1 0 1 0] at a1
  rw [e2, sides Q hA 0 1 0 (-1)] at a2
  have q1 := quarter_on_the_first_side Q hT 1 0
  have e0 : (⟨-0, 1, 0, 0⟩ : Num4) = ⟨0, 1, 0, 0⟩ := by rw [neg_zero]
  rw [e0] at q1
  have s1 := hT ⟨0, 0, 1, 0⟩
  have s2 := hT ⟨0, 0, 0, 1⟩
  have s3 := hT ⟨0, 0, -1, 0⟩
  have f1 : iTurn ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 1⟩ := by
    rw [iTurn_apply]
    ext <;> dsimp only <;> ring
  have f2 : iTurn ⟨0, 0, 0, 1⟩ = ⟨0, 0, -1, 0⟩ := by
    rw [iTurn_apply]
    ext <;> dsimp only
    ring
  have f3 : iTurn ⟨0, 0, -1, 0⟩ = ⟨0, 0, 0, -1⟩ := by
    rw [iTurn_apply]
    ext <;> dsimp only <;> ring
  rw [f1] at s1
  rw [f2] at s2
  rw [f3] at s3
  have a2' : Q ⟨1, 0, 0, 0⟩ + Q ⟨0, 0, 1, 0⟩ = lam * Q ⟨0, 0, 1, 0⟩ := by linarith
  have hpos : 0 < Q ⟨1, 0, 0, 0⟩ := lt_of_le_of_ne (hN _) (Ne.symm hU)
  have hv := hN ⟨0, 0, 1, 0⟩
  have h1 : lam * (Q ⟨1, 0, 0, 0⟩ - Q ⟨0, 0, 1, 0⟩) = 0 := by linear_combination a2' - a1
  rcases mul_eq_zero.mp h1 with h | h
  · rw [h] at a1
    linarith
  · have h2 : (lam - 2) * Q ⟨1, 0, 0, 0⟩ = 0 := by linear_combination (-1 : ℝ) * a1 - h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · exact absurd h3 hU

/-- **Item 3 with "keeps every share" in place of "keeps" and "doubles".** -/
theorem a_score_that_adds_across_the_sides_whose_every_share_the_quarter_turn_and_the_relay_keep_is_the_units_score_times_the_weight
    (Q : Num4 → ℝ) (hA : ∀ q, Q q = Q (partOn true q) + Q (partOn false q))
    (hN : ∀ q, 0 ≤ Q q) (hU : Q ⟨1, 0, 0, 0⟩ ≠ 0) (mu lam : ℝ)
    (hK : ∀ q, Q (iTurn q) = mu * Q q) (hL : ∀ q, Q (relay q) = lam * Q q) (q : Num4) :
    Q q = Q ⟨1, 0, 0, 0⟩ * (weight q : ℝ) := by
  have hmu := a_quarter_turn_that_keeps_every_share_of_a_score_never_below_nought_keeps_the_score Q hN hU mu hK
  have hT : ∀ q, Q (iTurn q) = Q q := fun q => by rw [hK q, hmu, one_mul]
  have hlam := a_relay_that_keeps_every_share_of_a_score_never_below_nought_doubles_the_score
    Q hA hT hN hU lam hL
  have hR : ∀ q, Q (relay q) = 2 * Q q := fun q => by rw [hL q, hlam]
  exact a_score_that_adds_across_the_sides_is_kept_by_the_quarter_turn_and_is_doubled_by_the_relay_is_the_units_score_times_the_weight
    Q hA hT hR q

/-- **The weight itself adds across the sides, is kept by the quarter turn and is doubled by the relay.** -/
theorem the_weight_adds_across_the_sides_is_kept_by_the_quarter_turn_and_is_doubled_by_the_relay :
    (∀ q : Num4, (weight q : ℝ) = (weight (partOn true q) : ℝ) + (weight (partOn false q) : ℝ)) ∧
    (∀ q : Num4, (weight (iTurn q) : ℝ) = (weight q : ℝ)) ∧
    (∀ q : Num4, (weight (relay q) : ℝ) = 2 * (weight q : ℝ)) := by
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
  · obtain ⟨r, x, y, z⟩ := q
    simp only [partOn, weight]
    push_cast
    ring
  · rw [iTurn_apply]
    simp only [weight]
    push_cast
    ring
  · simp only [relay, weight]
    push_cast
    ring

/-- **The relay cannot be dropped.** -/
theorem without_the_relay_a_score_that_adds_across_the_sides_and_is_kept_by_the_quarter_turn_is_not_forced :
    ∃ Q : Num4 → ℝ, (∀ q, Q q = Q (partOn true q) + Q (partOn false q)) ∧ (∀ q, Q (iTurn q) = Q q) ∧
      (∀ q, 0 ≤ Q q) ∧ Q (relay ⟨1, 0, 0, 1⟩) ≠ 2 * Q ⟨1, 0, 0, 1⟩ ∧
      Q ⟨2, 0, 0, 0⟩ ≠ Q ⟨1, 0, 0, 0⟩ * (weight ⟨2, 0, 0, 0⟩ : ℝ) := by
  refine ⟨fun q => |(q.r : ℝ)| + |(q.x : ℝ)| + |(q.y : ℝ)| + |(q.z : ℝ)|, fun q => ?_, fun q => ?_,
    fun q => ?_, ?_, ?_⟩
  · obtain ⟨r, x, y, z⟩ := q
    simp only [partOn, Int.cast_zero, abs_zero, add_zero, zero_add]
    ring
  · rw [iTurn_apply]
    simp only [Int.cast_neg, abs_neg]
    ring
  · positivity
  · norm_num [relay]
  · norm_num [weight]

end OneWay

section OnAJoint

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFSib.Links APFPaper6.TwoWays APFPaper6.TwoWaysGrid

/-- **On a joint: a score that adds across the four corners, that the common quarter turn keeps and that each
way's relay doubles is the first corner unit's score times the joint's weight.** -/
theorem a_score_on_a_joint_that_adds_across_the_corners_is_kept_by_the_common_quarter_turn_and_is_doubled_by_each_ways_relay_is_the_corner_units_score_times_the_joints_weight
    (Q : Joint2 → ℝ)
    (hA : ∀ J : Joint2, Q J = Q (partOn true J.1, ⟨0, 0, 0, 0⟩) + Q (partOn false J.1, ⟨0, 0, 0, 0⟩) +
      Q (⟨0, 0, 0, 0⟩, partOn true J.2) + Q (⟨0, 0, 0, 0⟩, partOn false J.2))
    (hT : ∀ J : Joint2, Q (jquarter J) = Q J)
    (hR2 : ∀ J : Joint2, Q (relay J.1, relay J.2) = 2 * Q J)
    (hR1 : ∀ J : Joint2, Q (swapJ (relay (swapJ J).1, relay (swapJ J).2)) = 2 * Q J)
    (J : Joint2) :
    Q J = Q (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) * (jweight J : ℝ) := by
  have Q0 : Q (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) = 0 := by
    have h : Q (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) = Q (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) + Q (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) +
        Q (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) + Q (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) := hA (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
    linarith
  have r0 : relay ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
    unfold relay
    ext <;> dsimp only <;> ring
  have q0 : quarter ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
    unfold quarter
    ext <;> dsimp only <;> ring
  have qi : ∀ q : Num4, quarter q = iTurn q := fun q => by
    rw [iTurn_apply]
    rfl
  -- the first row
  have hA1 : ∀ q : Num4, Q (q, ⟨0, 0, 0, 0⟩) =
      Q (partOn true q, ⟨0, 0, 0, 0⟩) + Q (partOn false q, ⟨0, 0, 0, 0⟩) := by
    intro q
    have h : Q (q, ⟨0, 0, 0, 0⟩) = Q (partOn true q, ⟨0, 0, 0, 0⟩) + Q (partOn false q, ⟨0, 0, 0, 0⟩) +
        Q (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) + Q (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) := hA (q, ⟨0, 0, 0, 0⟩)
    linarith
  have hT1 : ∀ q : Num4, Q (iTurn q, ⟨0, 0, 0, 0⟩) = Q (q, ⟨0, 0, 0, 0⟩) := by
    intro q
    have h : Q (quarter q, quarter ⟨0, 0, 0, 0⟩) = Q (q, ⟨0, 0, 0, 0⟩) := hT (q, ⟨0, 0, 0, 0⟩)
    rw [q0, qi] at h
    exact h
  have hR1' : ∀ q : Num4, Q (relay q, ⟨0, 0, 0, 0⟩) = 2 * Q (q, ⟨0, 0, 0, 0⟩) := by
    intro q
    have h : Q (relay q, relay ⟨0, 0, 0, 0⟩) = 2 * Q (q, ⟨0, 0, 0, 0⟩) := hR2 (q, ⟨0, 0, 0, 0⟩)
    rw [r0] at h
    exact h
  have F1 : ∀ q : Num4, Q (q, ⟨0, 0, 0, 0⟩) = Q (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) * (weight q : ℝ) := fun q =>
    a_score_that_adds_across_the_sides_is_kept_by_the_quarter_turn_and_is_doubled_by_the_relay_is_the_units_score_times_the_weight
      (fun q => Q (q, ⟨0, 0, 0, 0⟩)) hA1 hT1 hR1' q
  -- the second row
  have hA2 : ∀ q : Num4, Q (⟨0, 0, 0, 0⟩, q) =
      Q (⟨0, 0, 0, 0⟩, partOn true q) + Q (⟨0, 0, 0, 0⟩, partOn false q) := by
    intro q
    have h : Q (⟨0, 0, 0, 0⟩, q) = Q (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) + Q (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) +
        Q (⟨0, 0, 0, 0⟩, partOn true q) + Q (⟨0, 0, 0, 0⟩, partOn false q) := hA (⟨0, 0, 0, 0⟩, q)
    linarith
  have hT2 : ∀ q : Num4, Q (⟨0, 0, 0, 0⟩, iTurn q) = Q (⟨0, 0, 0, 0⟩, q) := by
    intro q
    have h : Q (quarter ⟨0, 0, 0, 0⟩, quarter q) = Q (⟨0, 0, 0, 0⟩, q) := hT (⟨0, 0, 0, 0⟩, q)
    rw [q0, qi] at h
    exact h
  have hR2' : ∀ q : Num4, Q (⟨0, 0, 0, 0⟩, relay q) = 2 * Q (⟨0, 0, 0, 0⟩, q) := by
    intro q
    have h : Q (relay ⟨0, 0, 0, 0⟩, relay q) = 2 * Q (⟨0, 0, 0, 0⟩, q) := hR2 (⟨0, 0, 0, 0⟩, q)
    rw [r0] at h
    exact h
  have F2 : ∀ q : Num4, Q (⟨0, 0, 0, 0⟩, q) = Q (⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩) * (weight q : ℝ) := fun q =>
    a_score_that_adds_across_the_sides_is_kept_by_the_quarter_turn_and_is_doubled_by_the_relay_is_the_units_score_times_the_weight
      (fun q => Q (⟨0, 0, 0, 0⟩, q)) hA2 hT2 hR2' q
  -- the two rows have one unit, by the first way's relay
  have hsw := hR1 (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  have esw : swapJ (relay (swapJ ((⟨1, 0, 0, 0⟩ : Num4), (⟨0, 0, 0, 0⟩ : Num4))).1,
      relay (swapJ ((⟨1, 0, 0, 0⟩ : Num4), (⟨0, 0, 0, 0⟩ : Num4))).2) = (⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩) := by
    simp [swapJ, relay]
  rw [esw] at hsw
  have hee : Q (⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩) = Q (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) + Q (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) +
      Q (⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩) + Q (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) := hA (⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩)
  have hunit : Q (⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩) = Q (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) := by linarith
  obtain ⟨q1, q2⟩ := J
  have h : Q (q1, q2) = Q (partOn true q1, ⟨0, 0, 0, 0⟩) + Q (partOn false q1, ⟨0, 0, 0, 0⟩) +
      Q (⟨0, 0, 0, 0⟩, partOn true q2) + Q (⟨0, 0, 0, 0⟩, partOn false q2) := hA (q1, q2)
  have h1 := hA1 q1
  have h2 := hA2 q2
  have h3 : Q (q1, q2) = Q (q1, ⟨0, 0, 0, 0⟩) + Q (⟨0, 0, 0, 0⟩, q2) := by linarith
  rw [h3, F1 q1, F2 q2, hunit]
  show Q (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) * (weight q1 : ℝ) + Q (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) * (weight q2 : ℝ) =
    Q (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) * ((weight q1 + weight q2 : ℤ) : ℝ)
  push_cast
  ring

end OnAJoint

section Tables

open APFPaper6.TurnRule3 APFSib.Score APFSib.ScoreShare APFPaper6.TwoWays

/-- **A table that scores every joint with itself k times its weight has its two entries at each pair of places
adding to 2k on the diagonal and to nought off it.** -/
theorem a_table_that_scores_every_joint_with_itself_k_times_its_weight_has_its_two_entries_adding_to_twice_k_on_the_diagonal_and_nought_off_it
    (G : Fin 8 → Fin 8 → ℝ) (k : ℝ) (hG : ∀ J : Joint2, form8 G J J = k * (jweight J : ℝ)) (i j : Fin 8) :
    G i j + G j i = if i = j then 2 * k else 0 := by
  have hI : ∀ u : Fin 8 → ℤ, APFPaper5.K1.tableForm G (fun i => (u i : ℝ)) (fun i => (u i : ℝ)) =
      k * APFPaper5.K1.tableForm (fun a b : Fin 8 => if a = b then (1 : ℝ) else 0)
        (fun i => (u i : ℝ)) (fun i => (u i : ℝ)) := by
    intro u
    have h := hG (ofCoords8 u)
    rw [form8_ofCoords8] at h
    have hw : ((jweight (ofCoords8 u) : ℤ) : ℝ) = ∑ i, (u i : ℝ) * (u i : ℝ) := by
      simp only [jweight, weight, ofCoords8, Fin.sum_univ_eight]
      push_cast
      ring
    rw [hw] at h
    rw [APFSib.JointTallyThm.tableForm_ident]
    exact h
  have e1 : ∀ a : Fin 8, (fun m => (((Pi.single a 1 : Fin 8 → ℤ) m : ℤ) : ℝ)) = Pi.single a (1 : ℝ) := by
    intro a
    funext m
    by_cases h : m = a
    · subst h
      rw [Pi.single_eq_same, Pi.single_eq_same, Int.cast_one]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, Int.cast_zero]
  have d : ∀ a : Fin 8, G a a = k := by
    intro a
    have h := hI (Pi.single a 1)
    rw [e1, APFSib.JointTallyThm.tableForm_single_single, APFSib.JointTallyThm.tableForm_single_single] at h
    simpa using h
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    have := d i
    linarith
  · rw [if_neg hij]
    have e2 : (fun m => (((Pi.single i 1 + Pi.single j 1 : Fin 8 → ℤ) m : ℤ) : ℝ)) =
        Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ) := by
      funext m
      rw [Pi.add_apply, Pi.add_apply, Int.cast_add]
      congr 1
      · exact congrFun (e1 i) m
      · exact congrFun (e1 j) m
    have h := hI (Pi.single i 1 + Pi.single j 1)
    rw [e2, APFSib.JointTallyThm.tableForm_add_add, APFSib.JointTallyThm.tableForm_add_add] at h
    simp only [APFSib.JointTallyThm.tableForm_single_single] at h
    simp [hij, Ne.symm hij] at h
    have di := d i
    have dj := d j
    linarith

/-- The table with one number on the diagonal and nought off it has its two entries adding so. -/
theorem the_table_with_one_number_on_the_diagonal_has_its_two_entries_adding_so (a : ℝ) (i j : Fin 8) :
    (fun i j : Fin 8 => if i = j then a else 0) i j + (fun i j : Fin 8 => if i = j then a else 0) j i =
      if i = j then 2 * a else 0 := by
  show (if i = j then a else 0) + (if j = i then a else 0) = if i = j then 2 * a else 0
  by_cases h : i = j
  · rw [if_pos h, if_pos h.symm, if_pos h]
    ring
  · rw [if_neg h, if_neg (fun (e : j = i) => h e.symm), if_neg h]
    ring

end Tables

section Shares

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.JointBridge APFSib.HoldWorld APFSib.JointFrag
  APFSib.JointFragH APFSib.Score APFSib.ScoreShare APFSib.SpanShare
open APFPaper6.MarkWorld APFPaper6.TwoWaysGrid

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {s0 : Fin 4 → S}

/-- A score on the span with the law and the two conditions of size, that on whole joints adds across the
corners, is kept by the common quarter turn and is doubled by each way's relay, is a table's, and that table's
two entries add to twice the corner unit's score on the diagonal and to nought off it. -/
theorem a_score_on_the_span_that_on_whole_joints_adds_across_the_corners_is_kept_by_the_quarter_turn_and_doubled_by_the_relays_is_a_tables
    (Q : (Fin 8 → ℝ) → ℝ)
    (hP : ∀ a b, Q (a + b) + Q (a - b) = 2 * Q a + 2 * Q b)
    (hN : ∀ a, 0 ≤ Q a)
    (hM : ∀ (t : ℝ) (a : Fin 8 → ℝ), 0 ≤ t → t ≤ 1 → Q (t • a) ≤ Q a)
    (hA : ∀ J : APFPaper6.TwoWays.Joint2, Q (coords8 J) =
      Q (coords8 (partOn true J.1, ⟨0, 0, 0, 0⟩)) + Q (coords8 (partOn false J.1, ⟨0, 0, 0, 0⟩)) +
      Q (coords8 (⟨0, 0, 0, 0⟩, partOn true J.2)) + Q (coords8 (⟨0, 0, 0, 0⟩, partOn false J.2)))
    (hT : ∀ J : APFPaper6.TwoWays.Joint2, Q (coords8 (APFPaper6.TwoWays.jquarter J)) = Q (coords8 J))
    (hR2 : ∀ J : APFPaper6.TwoWays.Joint2, Q (coords8 (relay J.1, relay J.2)) = 2 * Q (coords8 J))
    (hR1 : ∀ J : APFPaper6.TwoWays.Joint2,
      Q (coords8 (swapJ (relay (swapJ J).1, relay (swapJ J).2))) = 2 * Q (coords8 J)) :
    ∃ G : Fin 8 → Fin 8 → ℝ, (∀ v, Q v = APFPaper5.K1.tableForm G v v) ∧
      ∀ i j, G i j + G j i =
        if i = j then 2 * Q (coords8 (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)) else 0 := by
  obtain ⟨G, _, hG⟩ :=
    APFSib.SpanThm.a_score_on_real_parts_that_meets_the_parallelogram_law_never_below_nought_and_not_raised_by_scaling_down_is_the_double_sum_of_a_symmetric_table
      Q hP hN hM
  have hG' : ∀ v, Q v = APFPaper5.K1.tableForm G v v := hG
  have hW := a_score_on_a_joint_that_adds_across_the_corners_is_kept_by_the_common_quarter_turn_and_is_doubled_by_each_ways_relay_is_the_corner_units_score_times_the_joints_weight
    (fun J => Q (coords8 J)) hA hT hR2 hR1
  refine ⟨G, hG', ?_⟩
  exact a_table_that_scores_every_joint_with_itself_k_times_its_weight_has_its_two_entries_adding_to_twice_k_on_the_diagonal_and_nought_off_it
    G (Q (coords8 (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩))) (fun J => (hG' (coords8 J)).symm.trans (hW J))

/-- **On all eight real parts such a score is the corner unit's score times the sum of their squares.** -/
theorem a_score_on_the_span_that_on_whole_joints_adds_across_the_corners_is_kept_by_the_quarter_turn_and_doubled_by_the_relays_is_the_units_score_times_the_sum_of_the_squares
    (Q : (Fin 8 → ℝ) → ℝ)
    (hP : ∀ a b, Q (a + b) + Q (a - b) = 2 * Q a + 2 * Q b)
    (hN : ∀ a, 0 ≤ Q a)
    (hM : ∀ (t : ℝ) (a : Fin 8 → ℝ), 0 ≤ t → t ≤ 1 → Q (t • a) ≤ Q a)
    (hA : ∀ J : APFPaper6.TwoWays.Joint2, Q (coords8 J) =
      Q (coords8 (partOn true J.1, ⟨0, 0, 0, 0⟩)) + Q (coords8 (partOn false J.1, ⟨0, 0, 0, 0⟩)) +
      Q (coords8 (⟨0, 0, 0, 0⟩, partOn true J.2)) + Q (coords8 (⟨0, 0, 0, 0⟩, partOn false J.2)))
    (hT : ∀ J : APFPaper6.TwoWays.Joint2, Q (coords8 (APFPaper6.TwoWays.jquarter J)) = Q (coords8 J))
    (hR2 : ∀ J : APFPaper6.TwoWays.Joint2, Q (coords8 (relay J.1, relay J.2)) = 2 * Q (coords8 J))
    (hR1 : ∀ J : APFPaper6.TwoWays.Joint2,
      Q (coords8 (swapJ (relay (swapJ J).1, relay (swapJ J).2))) = 2 * Q (coords8 J))
    (v : Fin 8 → ℝ) :
    Q v = Q (coords8 (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)) * ∑ i, v i * v i := by
  obtain ⟨G, hG, hQ⟩ :=
    a_score_on_the_span_that_on_whole_joints_adds_across_the_corners_is_kept_by_the_quarter_turn_and_doubled_by_the_relays_is_a_tables
      Q hP hN hM hA hT hR2 hR1
  rw [hG v]
  exact APFSib.JointTallyThm.a_table_whose_two_entries_add_to_twice_k_on_the_diagonal_and_nought_off_it_scores_a_thing_with_itself_k_times_its_squared_size
    G _ hQ v

/-- **Where the corner unit's score is not nought, the share such a score gives is the world's weight, with
meetings read and with meetings held or read.** -/
theorem the_share_of_a_score_on_the_span_that_on_whole_joints_adds_across_the_corners_is_kept_by_the_quarter_turn_and_doubled_by_the_relays_is_the_worlds_weight
    (Q : (Fin 8 → ℝ) → ℝ)
    (hP : ∀ a b, Q (a + b) + Q (a - b) = 2 * Q a + 2 * Q b)
    (hN : ∀ a, 0 ≤ Q a)
    (hM : ∀ (t : ℝ) (a : Fin 8 → ℝ), 0 ≤ t → t ≤ 1 → Q (t • a) ≤ Q a)
    (hA : ∀ J : APFPaper6.TwoWays.Joint2, Q (coords8 J) =
      Q (coords8 (partOn true J.1, ⟨0, 0, 0, 0⟩)) + Q (coords8 (partOn false J.1, ⟨0, 0, 0, 0⟩)) +
      Q (coords8 (⟨0, 0, 0, 0⟩, partOn true J.2)) + Q (coords8 (⟨0, 0, 0, 0⟩, partOn false J.2)))
    (hT : ∀ J : APFPaper6.TwoWays.Joint2, Q (coords8 (APFPaper6.TwoWays.jquarter J)) = Q (coords8 J))
    (hR2 : ∀ J : APFPaper6.TwoWays.Joint2, Q (coords8 (relay J.1, relay J.2)) = 2 * Q (coords8 J))
    (hR1 : ∀ J : APFPaper6.TwoWays.Joint2,
      Q (coords8 (swapJ (relay (swapJ J).1, relay (swapJ J).2))) = 2 * Q (coords8 J))
    (hU : Q (coords8 (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)) ≠ 0) (σ : JMix) :
    (∀ x : Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Bool),
      shareOf Q σ x = APFSib.JointFrag.jointWeight σ x) ∧
    (∀ x : Σ t : TreeM (JAct4H A meets) (jsem4H sem meets) s0, (Fin (leafNM t) → Bool),
      shareOfH Q σ x = jointWeightH σ x) := by
  obtain ⟨G, hG, hQ⟩ :=
    a_score_on_the_span_that_on_whole_joints_adds_across_the_corners_is_kept_by_the_quarter_turn_and_doubled_by_the_relays_is_a_tables
      Q hP hN hM hA hT hR2 hR1
  obtain ⟨hR, hH⟩ := APFSib.SpanThm.the_share_of_a_score_that_is_a_tables_is_that_tables_share (A := A)
    (sem := sem) (meets := meets) (s0 := s0) Q G hG σ
  exact ⟨fun x => (hR x).trans
      (APFSib.JointTallyThm.with_meetings_read_the_share_of_a_table_whose_two_entries_add_so_is_the_worlds_weight
        G _ hQ hU σ x),
    fun x => (hH x).trans
      (APFSib.JointTallyThm.with_meetings_held_or_read_the_share_of_a_table_whose_two_entries_add_so_is_the_worlds_weight
        G _ hQ hU σ x)⟩

end Shares

section TheOneWorld

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.JointBridge APFSib.HoldWorld APFSib.JointFrag
  APFSib.JointFragH APFSib.Score APFSib.ScoreShare APFSib.SpanShare
open APFOne.Parity APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw
  APFSib.ResRetry APFSib.PrepProg APFSib.CZResource

/-- **On whole joints: for the one world, the far end as ruled gives, by the trace rule, the shares of the table
of every score that adds across the corners, is kept by the common quarter turn and is doubled by each way's
relay.** The score is the hinge's form of the table with the corner unit's score on the diagonal. -/
theorem for_the_one_world_the_far_end_as_ruled_gives_the_shares_of_the_table_of_every_score_that_adds_across_the_corners_is_kept_by_the_quarter_turn_and_doubled_by_the_relays
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (s0 : Fin 4 → Sit) (hs0 : par (s0 0).2.2 = par (s0 1).2.2)
    (Q : APFPaper6.TwoWays.Joint2 → ℝ)
    (hA : ∀ J : APFPaper6.TwoWays.Joint2, Q J =
      Q (APFPaper6.MarkWorld.partOn true J.1, ⟨0, 0, 0, 0⟩) + Q (APFPaper6.MarkWorld.partOn false J.1, ⟨0, 0, 0, 0⟩) +
      Q (⟨0, 0, 0, 0⟩, APFPaper6.MarkWorld.partOn true J.2) + Q (⟨0, 0, 0, 0⟩, APFPaper6.MarkWorld.partOn false J.2))
    (hT : ∀ J : APFPaper6.TwoWays.Joint2, Q (APFPaper6.TwoWays.jquarter J) = Q J)
    (hR2 : ∀ J : APFPaper6.TwoWays.Joint2,
      Q (APFPaper6.MarkWorld.relay J.1, APFPaper6.MarkWorld.relay J.2) = 2 * Q J)
    (hR1 : ∀ J : APFPaper6.TwoWays.Joint2,
      Q (APFPaper6.TwoWaysGrid.swapJ (APFPaper6.MarkWorld.relay (APFPaper6.TwoWaysGrid.swapJ J).1,
        APFPaper6.MarkWorld.relay (APFPaper6.TwoWaysGrid.swapJ J).2)) = 2 * Q J)
    (hU : Q (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) ≠ 0) :
    (∀ J, Q J = form8 (fun i j : Fin 8 => if i = j then Q (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) else 0) J J) ∧
    (∃ R : APFTarget.SoundRep (jointFragment sem oneWorldMeets s0),
      APFTarget.ProcessRep R (jointProcs sem oneWorldMeets s0) ∧ APFTarget.KSaturationClosure R ∧
      APFTarget.KProcessUnitary R (jointProcs sem oneWorldMeets s0) ∧
      ∀ (σ : JMix) (x : Σ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s0,
          (Fin (leafNM t) → Bool)),
        scoreShare (fun i j : Fin 8 => if i = j then Q (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) else 0) σ x =
          (APFTarget.tr (R.ρ σ * R.e x)).re) ∧
    (∃ R : APFTarget.SoundRep (jointFragmentH sem oneWorldMeets s0),
      APFTarget.ProcessRep R (jointProcsH sem oneWorldMeets s0) ∧ APFTarget.KSaturationClosure R ∧
      APFTarget.KProcessUnitary R (jointProcsH sem oneWorldMeets s0) ∧
      ∀ (σ : JMix) (x : Σ t : TreeM (JAct4H (fun _ => Fin 4) oneWorldMeets) (jsem4H sem oneWorldMeets) s0,
          (Fin (leafNM t) → Bool)),
        scoreShareH (fun i j : Fin 8 => if i = j then Q (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) else 0) σ x =
          (APFTarget.tr (R.ρ σ * R.e x)).re) := by
  have hW := a_score_on_a_joint_that_adds_across_the_corners_is_kept_by_the_common_quarter_turn_and_is_doubled_by_each_ways_relay_is_the_corner_units_score_times_the_joints_weight
    Q hA hT hR2 hR1
  have hQ := the_table_with_one_number_on_the_diagonal_has_its_two_entries_adding_so
    (Q (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩))
  obtain ⟨hR, hH⟩ :=
    APFSib.JointTallyThm.for_the_one_world_where_the_carriers_share_a_parity_the_far_end_as_ruled_gives_the_shares_of_every_table_whose_two_entries_add_so
      sem h0 h1 h2 h3 s0 hs0 (fun i j : Fin 8 => if i = j then Q (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) else 0)
      (Q (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)) hQ hU
  refine ⟨fun J => ?_, hR, hH⟩
  rw [hW J, APFSib.JointTallyThm.such_a_table_scores_a_joint_with_itself_k_times_its_weight _
    (Q (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)) hQ J]

/-- **On the span: for the one world, the far end as ruled gives, by the trace rule, the shares of every score
with the law and the two conditions of size there, that on whole joints adds across the corners, is kept by the
common quarter turn and is doubled by each way's relay.** -/
theorem for_the_one_world_the_far_end_as_ruled_gives_the_shares_of_every_score_on_the_span_that_on_whole_joints_adds_across_the_corners_is_kept_by_the_quarter_turn_and_doubled_by_the_relays
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (s0 : Fin 4 → Sit) (hs0 : par (s0 0).2.2 = par (s0 1).2.2)
    (Q : (Fin 8 → ℝ) → ℝ)
    (hP : ∀ a b, Q (a + b) + Q (a - b) = 2 * Q a + 2 * Q b)
    (hN : ∀ a, 0 ≤ Q a)
    (hM : ∀ (t : ℝ) (a : Fin 8 → ℝ), 0 ≤ t → t ≤ 1 → Q (t • a) ≤ Q a)
    (hA : ∀ J : APFPaper6.TwoWays.Joint2, Q (coords8 J) =
      Q (coords8 (APFPaper6.MarkWorld.partOn true J.1, ⟨0, 0, 0, 0⟩)) +
      Q (coords8 (APFPaper6.MarkWorld.partOn false J.1, ⟨0, 0, 0, 0⟩)) +
      Q (coords8 (⟨0, 0, 0, 0⟩, APFPaper6.MarkWorld.partOn true J.2)) +
      Q (coords8 (⟨0, 0, 0, 0⟩, APFPaper6.MarkWorld.partOn false J.2)))
    (hT : ∀ J : APFPaper6.TwoWays.Joint2, Q (coords8 (APFPaper6.TwoWays.jquarter J)) = Q (coords8 J))
    (hR2 : ∀ J : APFPaper6.TwoWays.Joint2,
      Q (coords8 (APFPaper6.MarkWorld.relay J.1, APFPaper6.MarkWorld.relay J.2)) = 2 * Q (coords8 J))
    (hR1 : ∀ J : APFPaper6.TwoWays.Joint2,
      Q (coords8 (APFPaper6.TwoWaysGrid.swapJ (APFPaper6.MarkWorld.relay (APFPaper6.TwoWaysGrid.swapJ J).1,
        APFPaper6.MarkWorld.relay (APFPaper6.TwoWaysGrid.swapJ J).2))) = 2 * Q (coords8 J))
    (hU : Q (coords8 (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)) ≠ 0) :
    (∃ R : APFTarget.SoundRep (jointFragment sem oneWorldMeets s0),
      APFTarget.ProcessRep R (jointProcs sem oneWorldMeets s0) ∧ APFTarget.KSaturationClosure R ∧
      APFTarget.KProcessUnitary R (jointProcs sem oneWorldMeets s0) ∧
      ∀ (σ : JMix) (x : Σ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s0,
          (Fin (leafNM t) → Bool)),
        shareOf Q σ x = (APFTarget.tr (R.ρ σ * R.e x)).re) ∧
    (∃ R : APFTarget.SoundRep (jointFragmentH sem oneWorldMeets s0),
      APFTarget.ProcessRep R (jointProcsH sem oneWorldMeets s0) ∧ APFTarget.KSaturationClosure R ∧
      APFTarget.KProcessUnitary R (jointProcsH sem oneWorldMeets s0) ∧
      ∀ (σ : JMix) (x : Σ t : TreeM (JAct4H (fun _ => Fin 4) oneWorldMeets) (jsem4H sem oneWorldMeets) s0,
          (Fin (leafNM t) → Bool)),
        shareOfH Q σ x = (APFTarget.tr (R.ρ σ * R.e x)).re) := by
  obtain ⟨⟨R, hP', hK, hV⟩, ⟨RH, hPH, hKH, hVH⟩⟩ :=
    APFSib.CleanClosingThm.for_the_one_world_where_the_carriers_share_a_parity_the_joint_meets_the_far_end_as_ruled_on_rank_four_from_the_joints_representation
      sem h0 h1 h2 h3 s0 hs0
  exact ⟨⟨R, hP', hK, hV, fun σ x =>
      ((the_share_of_a_score_on_the_span_that_on_whole_joints_adds_across_the_corners_is_kept_by_the_quarter_turn_and_doubled_by_the_relays_is_the_worlds_weight
        Q hP hN hM hA hT hR2 hR1 hU σ).1 x).trans (R.weight_trace σ x)⟩,
    ⟨RH, hPH, hKH, hVH, fun σ x =>
      ((the_share_of_a_score_on_the_span_that_on_whole_joints_adds_across_the_corners_is_kept_by_the_quarter_turn_and_doubled_by_the_relays_is_the_worlds_weight
        Q hP hN hM hA hT hR2 hR1 hU σ).2 x).trans (RH.weight_trace σ x)⟩⟩

end TheOneWorld

end APFSib.RelayThm
