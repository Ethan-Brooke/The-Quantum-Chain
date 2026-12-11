/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 336, 2026-12-01; not gated, not reviewed)
name: APFOne_the_parallelogram_law_from_a_crossing_bound_with_doubling_or_from_no_three_way_term_with_a_thing_and_its_opposite_scoring_alike_so_on_a_joint_it_gives_the_share
title: The parallelogram law from a crossing bound with doubling, or from no three-way term with a thing and its
 opposite scoring alike; so on a joint it gives the share. Doubling cannot be dropped
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-01 19:18 Pacific: "yes, try it", to this seat's question "Should I try
 the OpenAI route next? I'd assume 'a meeting's score is at most that of the two ways held apart' and see whether
 that, plus a crossing identity, gives the parallelogram law." His line of 18:38 pointing to the OpenAI preprint
 "Euclidean geometry in the asymptotic spectrum of tensors" (2026-11-24), its norm-rigidity lemma in the curvature
 section, read through a fetch tool's summary and not in full. The ruling record of 2026-11-27 05:27 (calls 26 to
 28): "the cost has no three-way term" is not ruled, and if the author holds it, it goes under K1. Sib's MSG_374
 and her note of row 272. This seat's row 271 (APFOne.ParallelogramThm). Sib's hinge (APFSib.Score) and her rows
 267 and 268. The common quarter turn (APFPaper6.TwoWays.jquarter).
status: PROVED, from the files named.
statement: in words. The crossing bound for a score q: q (a + b) + q (a - b) <= 2 q a + 2 q b. Doubling: q (a + a)
 = 4 q a. No three-way term: q (a + b + c) + q a + q b + q c = q (a + b) + q (a + c) + q (b + c).
 1. (a_crossing_bound_and_doubling_give_the_parallelogram_law) On any group whose sums do not depend on order, the
    crossing bound and doubling give the parallelogram law: the crossing done on the sum and the difference is
    doubling, which gives the bound the other way.
 2. (a_crossing_floor_and_doubling_give_the_parallelogram_law) The same with the bound the other way.
 3. (a_score_at_most_the_two_held_apart_at_every_meeting_that_quadruples_under_doubling_is_never_positive) The
    plain bound, a sum scoring at most its two parts, with doubling, leaves no positive score.
 4. (a_charge_of_one_for_each_number_held_meets_the_crossing_bound_and_not_the_law) On whole numbers, one for any
    number not nought and nought for nought meets the crossing bound, fails the law and fails doubling.
 5. (no_three_way_term_and_a_thing_and_its_opposite_scoring_alike_give_the_parallelogram_law) No three-way term,
    with a thing and its opposite scoring alike, gives the law. With row 271 the two are the law.
 6. (on_a_joint_a_score_kept_by_the_common_quarter_turn_scores_a_thing_and_its_opposite_alike) The common quarter
    turn done twice is the opposite, so a score it keeps scores a joint and its opposite alike.
 7. (on_a_joint_a_crossing_bound_and_doubling_give_the_hinges_form_with_a_symmetric_table) and
    (on_a_joint_a_score_kept_by_the_common_quarter_turn_with_no_three_way_term_is_the_hinges_form_with_a_symmetric_table)
    On a joint's eight whole-number coordinates either pair gives the hinge's form8 of a symmetric table.
 8. Rows 267 and 268 with either pair in place of a symmetric table (four theorems, named with_a_crossing_bound_...
    and with_no_three_way_term_...).
note: The crossing bound, doubling and no three-way term are hypotheses. Nothing here derives any of them from the
 six inputs or carries a score on records to one on numbers. Item 3 shows the wording "a meeting scores at most
 the two ways held apart", read of the score itself, cannot be the route: with doubling it leaves no positive
 score. In the preprint the bound on squares comes from a bound on ranks through a crossing of two wires; that
 step has no counterpart here. Item 4 shows a fixed charge per number held cannot stand in for doubling. Item 5
 meets the open call of 2026-11-27: if the author holds "no three-way term" under K1, then with the quarter turn
 keeping the score the law follows on whole-number coordinates. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged. Nothing here says a score is a probability.
-/
import Theorems.Thm_APFOne_a_score_that_meets_the_parallelogram_law_is_the_form_of_one_symmetric_table_on_whole_number_coordinates_so_on_a_joint_it_is_the_hinges_form

set_option autoImplicit false

namespace APFOne.CrossingThm

open APFOne.ParallelogramThm

section General

variable {M : Type} [AddCommGroup M] (q : M → ℝ)

/-- **A crossing bound and doubling give the parallelogram law.** If the two outlets of every crossing, the sum
and the difference, score at most twice the two held apart, and a thing met with itself scores four times
itself, the bound is the law. The crossing done twice is doubling, so the bound is met both ways. -/
theorem a_crossing_bound_and_doubling_give_the_parallelogram_law
    (hC : ∀ a b, q (a + b) + q (a - b) ≤ 2 * q a + 2 * q b) (hD : ∀ a, q (a + a) = 4 * q a) :
    ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b := by
  intro a b
  have h := hC (a + b) (a - b)
  rw [show a + b + (a - b) = a + a by abel, show a + b - (a - b) = b + b by abel, hD, hD] at h
  linarith [hC a b]

/-- **The same with the bound the other way.** If the outlets score at least twice the two held apart, and
doubling quadruples, the law holds. -/
theorem a_crossing_floor_and_doubling_give_the_parallelogram_law
    (hC : ∀ a b, 2 * q a + 2 * q b ≤ q (a + b) + q (a - b)) (hD : ∀ a, q (a + a) = 4 * q a) :
    ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b := by
  intro a b
  have h := hC (a + b) (a - b)
  rw [show a + b + (a - b) = a + a by abel, show a + b - (a - b) = b + b by abel, hD, hD] at h
  linarith [hC a b]

/-- **The plain bound leaves no positive score.** If a sum never scores more than its two parts and doubling
quadruples, no score is above nought. -/
theorem a_score_at_most_the_two_held_apart_at_every_meeting_that_quadruples_under_doubling_is_never_positive
    (hS : ∀ a b, q (a + b) ≤ q a + q b) (hD : ∀ a, q (a + a) = 4 * q a) : ∀ a, q a ≤ 0 := by
  intro a
  have h := hS a a
  rw [hD] at h
  linarith

/-- **Doubling is needed.** On whole numbers, the score that charges one for any number held and nothing for
nought meets the crossing bound, fails the parallelogram law, and does not quadruple under doubling. -/
theorem a_charge_of_one_for_each_number_held_meets_the_crossing_bound_and_not_the_law :
    (∀ a b : ℤ, ((if a + b = 0 then 0 else 1 : ℝ) + (if a - b = 0 then 0 else 1 : ℝ)) ≤
      2 * (if a = 0 then 0 else 1 : ℝ) + 2 * (if b = 0 then 0 else 1 : ℝ)) ∧
    ¬ (∀ a b : ℤ, ((if a + b = 0 then 0 else 1 : ℝ) + (if a - b = 0 then 0 else 1 : ℝ)) =
      2 * (if a = 0 then 0 else 1 : ℝ) + 2 * (if b = 0 then 0 else 1 : ℝ)) ∧
    ¬ (∀ a : ℤ, (if a + a = 0 then 0 else 1 : ℝ) = 4 * (if a = 0 then 0 else 1 : ℝ)) := by
  refine ⟨fun a b => ?_, fun h => ?_, fun h => ?_⟩
  · by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha; subst hb; norm_num
    · rw [if_neg hb, if_pos ha]
      split_ifs <;> norm_num
    · rw [if_neg ha, if_pos hb]
      split_ifs <;> norm_num
    · rw [if_neg ha, if_neg hb]
      split_ifs <;> norm_num
  · have h1 := h 1 1
    norm_num at h1
  · have h1 := h 1
    norm_num at h1

/-- **No three-way term, with a thing and its opposite scoring alike, gives the parallelogram law.** Take the third
thing to be the opposite of the second. -/
theorem no_three_way_term_and_a_thing_and_its_opposite_scoring_alike_give_the_parallelogram_law
    (h3 : ∀ a b c, q (a + b + c) + q a + q b + q c = q (a + b) + q (a + c) + q (b + c))
    (hN : ∀ a, q (-a) = q a) :
    ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b := by
  have h0 : q 0 = 0 := by
    have h := h3 0 0 0
    simp only [add_zero] at h
    linarith
  intro a b
  have h := h3 a b (-b)
  rw [show a + b + -b = a by abel, show a + -b = a - b by abel, show b + -b = (0 : M) by abel, hN b, h0] at h
  linarith

end General

section OnAJoint

open APFSib.Score

/-- **On a joint, a crossing bound and doubling give the hinge's form with a symmetric table.** -/
theorem on_a_joint_a_crossing_bound_and_doubling_give_the_hinges_form_with_a_symmetric_table
    (s : APFPaper6.TwoWays.Joint2 → ℝ)
    (hC : ∀ a b : Fin 8 → ℤ,
      s (ofCoords8 (a + b)) + s (ofCoords8 (a - b)) ≤ 2 * s (ofCoords8 a) + 2 * s (ofCoords8 b))
    (hD : ∀ a : Fin 8 → ℤ, s (ofCoords8 (a + a)) = 4 * s (ofCoords8 a)) :
    ∃ G : Fin 8 → Fin 8 → ℝ, Symm8 G ∧ ∀ J, s J = form8 G J J :=
  on_a_joint_the_parallelogram_law_gives_the_hinges_form_with_a_symmetric_table s
    (a_crossing_bound_and_doubling_give_the_parallelogram_law (fun v => s (ofCoords8 v)) hC hD)

/-- **The common quarter turn done twice is the opposite.** So a score the turn keeps scores a joint and its
opposite alike. -/
theorem on_a_joint_a_score_kept_by_the_common_quarter_turn_scores_a_thing_and_its_opposite_alike
    (s : APFPaper6.TwoWays.Joint2 → ℝ) (hK : ∀ J, s (APFPaper6.TwoWays.jquarter J) = s J) (a : Fin 8 → ℤ) :
    s (ofCoords8 (-a)) = s (ofCoords8 a) := by
  have e : ofCoords8 (-a) = APFPaper6.TwoWays.jquarter (APFPaper6.TwoWays.jquarter (ofCoords8 a)) := rfl
  rw [e, hK, hK]

/-- **On a joint, a score kept by the common quarter turn with no three-way term is the hinge's form with a
symmetric table.** -/
theorem on_a_joint_a_score_kept_by_the_common_quarter_turn_with_no_three_way_term_is_the_hinges_form_with_a_symmetric_table
    (s : APFPaper6.TwoWays.Joint2 → ℝ) (hK : ∀ J, s (APFPaper6.TwoWays.jquarter J) = s J)
    (h3 : ∀ a b c : Fin 8 → ℤ, s (ofCoords8 (a + b + c)) + s (ofCoords8 a) + s (ofCoords8 b) + s (ofCoords8 c) =
      s (ofCoords8 (a + b)) + s (ofCoords8 (a + c)) + s (ofCoords8 (b + c))) :
    ∃ G : Fin 8 → Fin 8 → ℝ, Symm8 G ∧ ∀ J, s J = form8 G J J :=
  on_a_joint_the_parallelogram_law_gives_the_hinges_form_with_a_symmetric_table s
    (no_three_way_term_and_a_thing_and_its_opposite_scoring_alike_give_the_parallelogram_law
      (fun v => s (ofCoords8 v)) h3
      (on_a_joint_a_score_kept_by_the_common_quarter_turn_scores_a_thing_and_its_opposite_alike s hK))

end OnAJoint

section Shares

open APFSib.Score APFSib.MTree APFSib.ResWorld APFSib.Fragment APFSib.JointBridge APFSib.JointFrag
  APFSib.ScoreShare

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {s0 : Fin 4 → S}

/-- **Row 267 with a crossing bound and doubling in place of a symmetric table.** -/
theorem with_a_crossing_bound_and_doubling_a_score_on_joints_meeting_the_hinges_other_three_conditions_gives_the_worlds_weight
    (s : APFPaper6.TwoWays.Joint2 → ℝ)
    (hC : ∀ a b : Fin 8 → ℤ,
      s (ofCoords8 (a + b)) + s (ofCoords8 (a - b)) ≤ 2 * s (ofCoords8 a) + 2 * s (ofCoords8 b))
    (hD : ∀ a : Fin 8 → ℤ, s (ofCoords8 (a + a)) = 4 * s (ofCoords8 a)) :
    ∃ G : Fin 8 → Fin 8 → ℝ, Symm8 G ∧ (∀ J, s J = form8 G J J) ∧
      ∀ c : ℝ, KeptByTheCommonQuarterTurn8 G → CornersApart8 G → CornerUnits8 G c → c ≠ 0 →
        ∀ (σ : JMix) (x : Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Bool)),
          scoreShare G σ x = jointWeight σ x :=
  with_the_parallelogram_law_a_score_on_joints_meeting_the_hinges_other_three_conditions_gives_the_worlds_weight s
    (a_crossing_bound_and_doubling_give_the_parallelogram_law (fun v => s (ofCoords8 v)) hC hD)

/-- **Row 268 with a crossing bound and doubling in place of a symmetric table.** -/
theorem with_a_crossing_bound_and_doubling_a_score_on_joints_kept_by_the_quarter_turn_that_agrees_with_K1_on_pairs_gives_the_worlds_weight
    (s : APFPaper6.TwoWays.Joint2 → ℝ)
    (hC : ∀ a b : Fin 8 → ℤ,
      s (ofCoords8 (a + b)) + s (ofCoords8 (a - b)) ≤ 2 * s (ofCoords8 a) + 2 * s (ofCoords8 b))
    (hD : ∀ a : Fin 8 → ℤ, s (ofCoords8 (a + a)) = 4 * s (ofCoords8 a)) :
    ∃ G : Fin 8 → Fin 8 → ℝ, Symm8 G ∧ (∀ J, s J = form8 G J J) ∧
      ∀ eps : ℝ, KeptByTheCommonQuarterTurn8 G → K1OnPairs8 G eps → eps ≠ 0 →
        ∀ (σ : JMix) (x : Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Bool)),
          scoreShare G σ x = jointWeight σ x :=
  with_the_parallelogram_law_a_score_on_joints_kept_by_the_quarter_turn_that_agrees_with_K1_on_pairs_gives_the_worlds_weight s
    (a_crossing_bound_and_doubling_give_the_parallelogram_law (fun v => s (ofCoords8 v)) hC hD)

/-- **Row 267 with no three-way term and the quarter turn keeping the score in place of a symmetric table.** -/
theorem with_no_three_way_term_a_score_on_joints_kept_by_the_quarter_turn_meeting_the_hinges_other_three_conditions_gives_the_worlds_weight
    (s : APFPaper6.TwoWays.Joint2 → ℝ) (hK : ∀ J, s (APFPaper6.TwoWays.jquarter J) = s J)
    (h3 : ∀ a b c : Fin 8 → ℤ, s (ofCoords8 (a + b + c)) + s (ofCoords8 a) + s (ofCoords8 b) + s (ofCoords8 c) =
      s (ofCoords8 (a + b)) + s (ofCoords8 (a + c)) + s (ofCoords8 (b + c))) :
    ∃ G : Fin 8 → Fin 8 → ℝ, Symm8 G ∧ (∀ J, s J = form8 G J J) ∧
      ∀ c : ℝ, KeptByTheCommonQuarterTurn8 G → CornersApart8 G → CornerUnits8 G c → c ≠ 0 →
        ∀ (σ : JMix) (x : Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Bool)),
          scoreShare G σ x = jointWeight σ x :=
  with_the_parallelogram_law_a_score_on_joints_meeting_the_hinges_other_three_conditions_gives_the_worlds_weight s
    (no_three_way_term_and_a_thing_and_its_opposite_scoring_alike_give_the_parallelogram_law
      (fun v => s (ofCoords8 v)) h3
      (on_a_joint_a_score_kept_by_the_common_quarter_turn_scores_a_thing_and_its_opposite_alike s hK))

/-- **Row 268 with no three-way term and the quarter turn keeping the score in place of a symmetric table.** -/
theorem with_no_three_way_term_a_score_on_joints_kept_by_the_quarter_turn_that_agrees_with_K1_on_pairs_gives_the_worlds_weight
    (s : APFPaper6.TwoWays.Joint2 → ℝ) (hK : ∀ J, s (APFPaper6.TwoWays.jquarter J) = s J)
    (h3 : ∀ a b c : Fin 8 → ℤ, s (ofCoords8 (a + b + c)) + s (ofCoords8 a) + s (ofCoords8 b) + s (ofCoords8 c) =
      s (ofCoords8 (a + b)) + s (ofCoords8 (a + c)) + s (ofCoords8 (b + c))) :
    ∃ G : Fin 8 → Fin 8 → ℝ, Symm8 G ∧ (∀ J, s J = form8 G J J) ∧
      ∀ eps : ℝ, KeptByTheCommonQuarterTurn8 G → K1OnPairs8 G eps → eps ≠ 0 →
        ∀ (σ : JMix) (x : Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Bool)),
          scoreShare G σ x = jointWeight σ x :=
  with_the_parallelogram_law_a_score_on_joints_kept_by_the_quarter_turn_that_agrees_with_K1_on_pairs_gives_the_worlds_weight s
    (no_three_way_term_and_a_thing_and_its_opposite_scoring_alike_give_the_parallelogram_law
      (fun v => s (ofCoords8 v)) h3
      (on_a_joint_a_score_kept_by_the_common_quarter_turn_scores_a_thing_and_its_opposite_alike s hK))

end Shares

end APFOne.CrossingThm
