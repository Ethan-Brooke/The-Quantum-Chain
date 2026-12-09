/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFPaper6_on_the_longest_real_wave_of_a_ring_of_L_places_one_cycle_of_the_rule_turns_one_part_against_the_other_by_eight_pi_over_L_after_a_common_turn
title: On a real wave turned by an angle at each hop, one cycle of the rule, read in the K layer, is sixty-four times the relative turn by four times the angle after a common turn; so on the longest wave of a ring of L places it turns component B against component A by eight pi over L
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 21:09 Pacific time: "Let’s close the bigger gaps". A direction. No
 ruling. The builder's pass 222 wave file; Sib's trigonometric file of 21:30 (call 6 of Sib's tee-up, ruled
 "Proceed as advised" at 21:11).
status: Ordinary algebra and trigonometry on SUPPLIED definitions. No declared input is used. A wave is a
 pattern along the first axis in which each hop on turns both components by the unit turn of one angle.
statement: in words.
 1. The one-hop turn by an angle taken twice is the turn by twice the angle, and taken four times, the turn
    by four times the angle.
 2. So on a real wave turned by theta at each hop, one cycle read in the K layer is sixty-four times the
    relative turn by four theta, after a common turn back by two theta.
 3. On the longest wave of a ring of L places, theta = 2 pi / L, that relative turn is by 8 pi / L, the step
    Sib's continuity file takes; it is also Sib's turn by 2 pi / L taken four times.
 4. Such a wave exists from every held state and every angle.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Theorems.Thm_APFPaper6_on_a_wave_with_real_parts_one_cycle_of_the_rule_turns_one_part_against_the_other_by_the_wave_taken_four_hops_up_to_a_common_turn
import Theorems.Thm_APFSib_a_relative_turn_by_an_angle_taken_n_times_is_the_relative_turn_by_n_times_the_angle_so_four_hops_of_the_longest_wave_turn_by_eight_pi_over_L

set_option autoImplicit false

namespace APFPaper6.TurnRuleK

open APFPaper6.TurnRule3 APFPaper5.K3 Real

/-- 1a. The one-hop turn taken twice is the turn by twice the angle. -/
theorem the_turn_taken_twice_is_the_turn_by_twice_the_angle (theta : ℝ) :
    cos theta * cos theta - sin theta * sin theta = cos (2 * theta) ∧
      2 * cos theta * sin theta = sin (2 * theta) := by
  have e : 2 * theta = theta + theta := by ring
  rw [e, cos_add, sin_add]
  exact ⟨rfl, by ring⟩

/-- 1b. Taken four times, it is the turn by four times the angle. -/
theorem the_turn_taken_four_times_is_the_turn_by_four_times_the_angle (theta : ℝ) :
    (cos theta * cos theta - sin theta * sin theta) * (cos theta * cos theta - sin theta * sin theta) -
        (2 * cos theta * sin theta) * (2 * cos theta * sin theta) = cos (4 * theta) ∧
      2 * (cos theta * cos theta - sin theta * sin theta) * (2 * cos theta * sin theta) =
        sin (4 * theta) := by
  obtain ⟨h1, h2⟩ := the_turn_taken_twice_is_the_turn_by_twice_the_angle theta
  obtain ⟨h3, h4⟩ := the_turn_taken_twice_is_the_turn_by_twice_the_angle (2 * theta)
  rw [h1, h2]
  have e : 2 * (2 * theta) = 4 * theta := by ring
  rw [e] at h3 h4
  exact ⟨h3, h4⟩

/-- 2. On a real wave turned by `theta` at each hop, one cycle read in the K layer is sixty-four times the
relative turn by four theta, after a common turn back by two theta. -/
theorem on_a_wave_turned_by_an_angle_one_cycle_is_the_relative_turn_by_four_times_the_angle
    (F : ℤ → NumK ℝ) (x : TurnRule3.V3) (theta : ℝ)
    (hw : ∀ t : ℤ, heldOfK (F (t + 1)) = commonTurn (cos theta) (sin theta) (heldOfK (F t))) :
    heldOfK (runK [1, 2, 2, 1, 0, 0] (alongFirstK F) x) =
      scaleHeld 64 (relativeTurn (cos (4 * theta)) (sin (4 * theta))
        (commonTurn (cos (2 * theta)) (-(sin (2 * theta))) (heldOfK (F x.x)))) := by
  have hu : cos theta * cos theta + sin theta * sin theta = 1 := by nlinarith [sin_sq_add_cos_sq theta]
  obtain ⟨h, _⟩ :=
    on_a_wave_turned_by_each_hop_one_cycle_turns_one_component_against_the_other_by_four_hops F x
      (cos theta) (sin theta) hu hw
  rw [h]
  obtain ⟨h1, h2⟩ := the_turn_taken_twice_is_the_turn_by_twice_the_angle theta
  obtain ⟨h3, h4⟩ := the_turn_taken_four_times_is_the_turn_by_four_times_the_angle theta
  rw [h3, h4, h1, h2]

/-- 3. On the longest wave of a ring of `L` places one cycle turns component B against component A by
`8 pi / L`, after a common turn; and that relative turn is Sib's turn by `2 pi / L` taken four times. -/
theorem on_the_longest_wave_of_a_ring_one_cycle_turns_by_eight_pi_over_L
    (F : ℤ → NumK ℝ) (x : TurnRule3.V3) (L : ℝ)
    (hw : ∀ t : ℤ, heldOfK (F (t + 1)) =
      commonTurn (cos (2 * π / L)) (sin (2 * π / L)) (heldOfK (F t))) :
    heldOfK (runK [1, 2, 2, 1, 0, 0] (alongFirstK F) x) =
        scaleHeld 64 (relativeTurn (cos (8 * π / L)) (sin (8 * π / L))
          (commonTurn (cos (4 * π / L)) (-(sin (4 * π / L))) (heldOfK (F x.x)))) ∧
      ∀ h : Held2, relativeTurn (cos (8 * π / L)) (sin (8 * π / L)) h =
        (relativeTurn (cos (2 * π / L)) (sin (2 * π / L)))^[4] h := by
  refine ⟨?_, fun h => (APFSib.OurCarrier.four_hops_of_the_longest_wave_turn_by_eight_pi_over_L L h).symm⟩
  rw [on_a_wave_turned_by_an_angle_one_cycle_is_the_relative_turn_by_four_times_the_angle F x (2 * π / L) hw]
  have e1 : 4 * (2 * π / L) = 8 * π / L := by ring
  have e2 : 2 * (2 * π / L) = 4 * π / L := by ring
  rw [e1, e2]

/-- 4. Such a wave exists from every held state and every angle: at the place numbered t it holds the
state turned by t times the angle. -/
theorem a_wave_turned_by_any_angle_exists_from_every_held_state (h0 : Held2) (theta : ℝ) :
    ∃ F : ℤ → NumK ℝ, heldOfK (F 0) = h0 ∧
      ∀ t : ℤ, heldOfK (F (t + 1)) = commonTurn (cos theta) (sin theta) (heldOfK (F t)) := by
  refine ⟨fun t => ⟨(commonTurn (cos (t * theta)) (sin (t * theta)) h0).a1,
      (commonTurn (cos (t * theta)) (sin (t * theta)) h0).a2,
      (commonTurn (cos (t * theta)) (sin (t * theta)) h0).b1,
      -(commonTurn (cos (t * theta)) (sin (t * theta)) h0).b2⟩, ?_, fun t => ?_⟩
  · ext <;> simp [heldOfK, commonTurn]
  · have e : ((t + 1 : ℤ) : ℝ) * theta = theta + (t : ℝ) * theta := by push_cast; ring
    have hk : ∀ u : ℤ, heldOfK ⟨(commonTurn (cos (u * theta)) (sin (u * theta)) h0).a1,
        (commonTurn (cos (u * theta)) (sin (u * theta)) h0).a2,
        (commonTurn (cos (u * theta)) (sin (u * theta)) h0).b1,
        -(commonTurn (cos (u * theta)) (sin (u * theta)) h0).b2⟩ =
          commonTurn (cos (u * theta)) (sin (u * theta)) h0 := by
      intro u; ext <;> simp [heldOfK]
    show heldOfK ⟨_, _, _, _⟩ = commonTurn (cos theta) (sin theta) (heldOfK ⟨_, _, _, _⟩)
    rw [hk, hk, e, APFSib.OurCarrier.two_common_turns_add_their_angles]

end APFPaper6.TurnRuleK
