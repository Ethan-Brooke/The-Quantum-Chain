/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-26; not gated, not reviewed)
name: APFSib_the_first_part_of_the_continuity_clause_typed_for_the_turns_made_by_running_the_rule_so_the_clause_holds_to_any_fineness_on_that_family
title: The first part of the continuity clause, typed for the family of pass 143: the number between a state of equal shares and the state with both parts alike is half of one plus the cosine of the turn between; every value from nought to one is within a quarter step of the number after some count of cycles; so, with the builder's pass 143, the clause holds to any fineness on rings large enough
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word to this seat, 2026-11-26 19:05 Pacific: "Next find our carrier - just made
 headway here recently". A direction. No ruling. Builds on the builder's pass 143
 (Def_APFPaper6_TurnsMadeByRunningTheRule; Thm_APFPaper6_turns_made_by_running_the_rule_meet_the_second_
 and_third_parts_of_the_continuity_clause), whose note says part one was "by machine and by hand" only, and
 on the author's ruling of 2026-11-20 20:20 HST that running the rule on a long wave is an admissible turn
 for the continuity clause.
status: Ordinary mathematics on the K layer's Held2 and on the real cosine. No declared input is used.
 The step of the turn on a ring of L places is taken as 8 pi / L, as pass 143's note gives it. That one
 cycle of the rule turns a real wave so is NOT typed here: pass 143 types it for whole-number patterns
 and has it for real waves by machine.
statement: in words.
 1. The number between a state of equal shares, B turned by phi from A, and the state with both parts
    alike is (1 + cos phi) / 2.
 2. A common turn by a unit leaves that number unchanged.
 3. A relative turn by psi of the state turned by phi is the state turned by phi + psi.
 4. For any start and any positive step, every value from nought to one is within a quarter of the step of
    (1 + cos (start + j step)) / 2 for some whole count j.
 5. So that number ranges over nought to one at a quarter of the step.
 6. On rings of n + 1 places, with step 8 pi / (n + 1), it ranges over nought to one to any fineness once
    the ring is large enough.
 7. With pass 143, the continuity clause to any fineness holds for the turns made by running the rule on
    this family, with the relation number of 1.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Theorems.Thm_APFPaper6_turns_made_by_running_the_rule_meet_the_second_and_third_parts_of_the_continuity_clause
import Definitions.Def_APFPaper5_K3_MarkOfHeld
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Round

set_option autoImplicit false

namespace APFSib.OurCarrier

open APFPaper5.K3 Real

/-- A state of equal shares, component B turned by `phi` from component A. -/
noncomputable def turnedBy (phi : ℝ) : Held2 := ⟨1, 0, cos phi, sin phi⟩

/-- The state with both parts alike. -/
def bothAlike : Held2 := ⟨1, 0, 1, 0⟩

/-- 1. The number between a state of equal shares and the state with both parts alike. -/
theorem the_number_between_a_state_of_equal_shares_and_both_alike_is_half_one_plus_the_cosine
    (phi : ℝ) :
    overlap (turnedBy phi) bothAlike / (totalCost (turnedBy phi) * totalCost bothAlike) =
      (1 + cos phi) / 2 := by
  have hc := sin_sq_add_cos_sq phi
  have h1 : totalCost (turnedBy phi) = 2 := by
    simp only [totalCost, recA, recB, turnedBy]; nlinarith
  have h2 : totalCost bothAlike = 2 := by norm_num [totalCost, recA, recB, bothAlike]
  have h3 : overlap (turnedBy phi) bothAlike = 2 + 2 * cos phi := by
    simp only [overlap, turnedBy, bothAlike]; nlinarith
  rw [h1, h2, h3]; ring

/-- 2. A common turn by a unit changes neither the overlap nor the cost. -/
theorem a_common_turn_by_a_unit_leaves_the_number_between_unchanged (c s : ℝ) (hu : c * c + s * s = 1)
    (h k : Held2) :
    overlap (commonTurn c s h) k = overlap h k ∧ totalCost (commonTurn c s h) = totalCost h := by
  constructor
  · have e : overlap (commonTurn c s h) k = (c * c + s * s) * overlap h k := by
      simp only [overlap, commonTurn]; ring
    rw [e, hu, one_mul]
  · have e : totalCost (commonTurn c s h) = (c * c + s * s) * totalCost h := by
      simp only [totalCost, recA, recB, commonTurn]; ring
    rw [e, hu, one_mul]

/-- 3. A relative turn by `psi` of the state turned by `phi` is the state turned by `phi + psi`. -/
theorem a_relative_turn_adds_to_the_turn_between (phi psi : ℝ) :
    relativeTurn (cos psi) (sin psi) (turnedBy phi) = turnedBy (phi + psi) := by
  simp only [relativeTurn, turnedBy, cos_add, sin_add]
  ext <;> simp only <;> ring

/-- 4. Every value from nought to one is within a quarter step of the number after some count. -/
theorem every_value_from_nought_to_one_is_within_a_quarter_step_of_some_count (theta0 delta : ℝ)
    (hd : 0 < delta) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ j : ℤ, |(1 + cos (theta0 + j * delta)) / 2 - t| ≤ delta / 4 := by
  set phi := arccos (2 * t - 1) with hphi
  have hcos : cos phi = 2 * t - 1 := cos_arccos (by linarith) (by linarith)
  set j : ℤ := round ((phi - theta0) / delta) with hj
  refine ⟨j, ?_⟩
  have hr : |(phi - theta0) / delta - (j : ℝ)| ≤ 1 / 2 := abs_sub_round _
  have hx : |theta0 + j * delta - phi| ≤ delta / 2 := by
    have e : theta0 + j * delta - phi = -(delta * ((phi - theta0) / delta - (j : ℝ))) := by
      field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos hd]
    nlinarith
  have hl := abs_cos_sub_cos_le (theta0 + j * delta) phi
  have e2 : (1 + cos (theta0 + j * delta)) / 2 - t = (cos (theta0 + j * delta) - cos phi) / 2 := by
    rw [hcos]; ring
  rw [e2, abs_div, abs_two]
  linarith

/-- 5. So that number ranges over nought to one at a quarter of the step. -/
theorem the_number_ranges_from_nought_to_one_at_a_quarter_step (theta0 delta : ℝ) (hd : 0 < delta) :
    RangesAtResolution (fun j : ℤ => (1 + cos (theta0 + j * delta)) / 2) 0 1 (delta / 4) :=
  ⟨by norm_num, fun t h0 h1 => every_value_from_nought_to_one_is_within_a_quarter_step_of_some_count
    theta0 delta hd t h0 h1⟩

/-- The relation number of pass 143's family on a ring of `n + 1` places: the turn between moves by
`8 pi / (n + 1)` each cycle. -/
noncomputable def relOnRing (theta0 : ℝ) (n : ℕ) (j : ℤ) : ℝ :=
  (1 + cos (theta0 + j * (8 * π / ((n : ℝ) + 1)))) / 2

/-- 6. On rings large enough the number ranges over nought to one to any fineness. -/
theorem on_rings_large_enough_the_number_ranges_to_any_fineness (theta0 : ℝ) (eps : ℝ) (he : 0 < eps) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → RangesAtResolution (relOnRing theta0 n) 0 1 eps := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * π / eps)
  refine ⟨N, fun n hn => ?_⟩
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hstep : 0 < 8 * π / ((n : ℝ) + 1) := by positivity
  have hr := the_number_ranges_from_nought_to_one_at_a_quarter_step theta0 _ hstep
  refine ⟨hr.1, fun t h0 h1 => ?_⟩
  obtain ⟨s, hs⟩ := hr.2 t h0 h1
  refine ⟨s, le_trans hs ?_⟩
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 2 * π / eps < (n : ℝ) + 1 := by linarith
  have h3 : 2 * π < eps * ((n : ℝ) + 1) := by
    rw [div_lt_iff₀ he] at h2; linarith
  rw [div_div, div_le_iff₀ (by positivity)]
  nlinarith [pi_pos]

/-- 7. With pass 143: the continuity clause to any fineness holds for the turns made by running the rule
on this family. -/
theorem the_continuity_clause_to_any_fineness_holds_for_the_turns_made_by_running_the_rule (theta0 : ℝ) :
    ContinuityToAnyFineness (fun _ : ℕ => ℤ) (relOnRing theta0) 0 1
      (fun _ => APFPaper6.TurnRule3.runTurns) :=
  APFPaper6.TurnRule3.the_clause_to_any_fineness_for_turns_made_by_running_the_rule (relOnRing theta0)
    0 1 (fun eps he => on_rings_large_enough_the_number_ranges_to_any_fineness theta0 eps he)

/-- The relation number of the family is the K layer's number between the state after `j` cycles and
the state with both parts alike. -/
theorem the_relation_number_is_the_number_between_the_state_after_j_cycles_and_both_alike
    (theta0 : ℝ) (n : ℕ) (j : ℤ) :
    relOnRing theta0 n j =
      overlap (turnedBy (theta0 + j * (8 * π / ((n : ℝ) + 1)))) bothAlike /
        (totalCost (turnedBy (theta0 + j * (8 * π / ((n : ℝ) + 1)))) * totalCost bothAlike) := by
  rw [the_number_between_a_state_of_equal_shares_and_both_alike_is_half_one_plus_the_cosine]; rfl

/-- Running `m` more cycles is a relative turn by `m` steps, on this family. -/
theorem running_m_more_cycles_is_a_relative_turn_by_m_steps (theta0 : ℝ) (n : ℕ) (j m : ℤ) :
    turnedBy (theta0 + ((APFPaper6.TurnRule3.runMore m j : ℤ) : ℝ) * (8 * π / ((n : ℝ) + 1))) =
      relativeTurn (cos (m * (8 * π / ((n : ℝ) + 1)))) (sin (m * (8 * π / ((n : ℝ) + 1))))
        (turnedBy (theta0 + j * (8 * π / ((n : ℝ) + 1)))) := by
  rw [a_relative_turn_adds_to_the_turn_between]
  simp only [APFPaper6.TurnRule3.runMore, Int.cast_add]
  ring_nf

end APFSib.OurCarrier
