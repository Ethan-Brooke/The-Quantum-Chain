/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed,
 not released)
name: APFMark_two_modulators_read_as_the_number_of_a_place_of_the_grid_world_a_knock_of_both_is_its_common_turn_and_a_gain_of_a_side_keeps_one_modulator_and_drops_the_other
title: Two modulators read as the number of a place of the grid world: a knock of both is the turn in place by one unit and the grid world's common turn; both sides of the place are open; a gain of a side keeps one modulator and drops the other; and what the dropped one did leaves no trace
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 16:41 Pacific time: "yes", in answer to this seat's question "Shall I
 join the two worlds next, with the modulator's knock as the turn that keeps no record and the grid world's
 makings as the recorded steps?" A direction. No ruling.
 Both worlds were already tied to the K layer's carrier, each from its own side: the knock by pass 207
 (knocking_both_modulators_is_the_common_quarter_turn), the grid world by this seat's file of 2026-11-19
 (a_common_quarter_turn_is_the_quarter_turn_of_the_carrier). This file composes the two.
 The author's ruling of 2026-11-19 22:39 HST, "yes", to this seat's "Are the signs of a way's number held
 and not recorded, yes or no?", is the ruling this reading gives a model of.
consumes_inputs: none. Every statement is about SUPPLIED data: the modulator of the worlds of arrangements,
 the numbers of the grid world, the mark world of 2026-11-20, and a READING of the first as the second. The
 reading is this seat's and has one choice in it, which value is which sign. Nothing here is derived from
 the inputs. The clause on use is met by fiat in the worlds named. A2's formal fidelity is NOT CERTIFIED
 and A2 is not used here.
statement: in words.
 1. Two modulators read as signs are the number of a place: as two held components it is the K layer's
    reading of pass 207, and one modulator alone is a number wholly on the first heading.
 2. With the rings settled, a knock of both modulators is the grid world's turn in place by the unit
    (0, 1, 0, 0). A knock of one alone turns one part a quarter and leaves the other.
 3. The same knock of both, for the pattern on the first axis, is the grid world's common turn: every
    number multiplied by that unit on the far side. That turn passes through every table of the rule and
    keeps every weight.
 4. Both sides of the place are open, and each part has weight two. So in the mark world of 2026-11-20 a
    gain of either side can follow, and after it that side can be gained again and the other cannot.
 5. A gain of the first side leaves the first modulator alone and a gain of the second leaves the second.
 6. What the dropped modulator did before the gain leaves no trace after it.
 7. A knock of the kept modulator, before the gain or after, comes to the same, and what is left stays
    wholly on its side.
 8. In one context of the worlds of arrangements, with both parts settled, a knock of each place is the
    turn in place by the unit.
what this does NOT say: that the two worlds are one world (no fragment of one is a fragment of the other,
 and no form is checked of a joined world); that a gain acts on the modulators (in the worlds of
 arrangements nothing drops a modulator; the gain is the grid world's, taken on the number read); that
 the turn keeps no record in the grid world (the grid world has no fragment for a turn in place; that a
 knock under a kept record keeps no further record is pass 212's, in the worlds of arrangements); anything
 about how often a side is gained.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
axioms: see axiom_audit_pass215_the_join_at_a_place_output.txt.
-/
import Definitions.Def_APFMark_TwoModulatorsReadAsTheNumberOfAPlaceOfTheGridWorld
import Definitions.Def_APFPaper6_ATurnInPlace
import Theorems.Thm_APFMark_two_modulators_in_one_context_each_places_part_runs_as_the_one_modulator_context_the_two_knocks_commute_and_the_carriers_records_see_only_the_difference_of_the_two_counts
import Theorems.Thm_APFMark_a_knock_of_the_modulator_read_as_signs_is_the_carriers_quarter_turn_knocking_two_together_changes_none_of_the_carriers_records_and_knocking_one_alone_changes_a_cross_term
import Theorems.Thm_APFPaper6_a_place_is_a_two_component_carrier
import Theorems.Thm_APFPaper6_a_mark_and_a_making_at_a_place

set_option autoImplicit false

namespace APFMark.Wired

open LawsOfForm
open APFMark.Inside (knockIn cellIn modulator readsCell twoModulators knockFirst knockSecond firstOf
  secondOf twoAsHeld signOf outputsAsCoords signZ numOfTwo numOfOne)

/-! ## The reading -/

/-- A whole sign read as a real number is the sign. -/
theorem a_whole_sign_read_as_a_real_number_is_the_sign (b : Bool) :
    ((signZ b : ℤ) : ℝ) = signOf b := by
  cases b <;> simp [signZ, signOf]

/-- The whole sign of a value turned over is the whole sign reversed. -/
theorem the_whole_sign_of_a_value_turned_over_is_the_whole_sign_reversed (b : Bool) :
    signZ (!b) = -signZ b := by
  cases b <;> rfl

/-- A whole sign is not nought, and its square is one. -/
theorem a_whole_sign_is_not_nought_and_its_square_is_one (b : Bool) :
    signZ b ≠ 0 ∧ signZ b ^ 2 = 1 := by
  cases b <;> decide

/-- Two modulators read as signs are the number of a place: as two held components it is the K
layer's reading of pass 207, and one modulator alone is a number wholly on the first heading. -/
theorem two_modulators_read_as_signs_are_the_number_of_a_place_of_the_grid_world
    (z1 z2 : St modulator) :
    APFPaper6.TurnRule3.heldOf (numOfTwo z1 z2).r (numOfTwo z1 z2).x (numOfTwo z1 z2).y
        (numOfTwo z1 z2).z = twoAsHeld z1 z2 ∧
      APFPaper6.TurnRule3.coordsOf (numOfOne z1).r (numOfOne z1).x (numOfOne z1).y (numOfOne z1).z =
        outputsAsCoords z1 := by
  refine ⟨?_, ?_⟩
  · apply APFPaper5.K3.Held2.ext <;> exact a_whole_sign_read_as_a_real_number_is_the_sign _
  · simp [APFPaper6.TurnRule3.coordsOf, numOfOne, outputsAsCoords,
      a_whole_sign_read_as_a_real_number_is_the_sign]

/-! ## The knock is the grid world's turn -/

/-- With the rings settled, a knock of both modulators is the grid world's turn in place by the unit
(0, 1, 0, 0). -/
theorem with_the_rings_settled_a_knock_of_both_modulators_is_the_turn_in_place_by_the_unit
    (z1 z2 : St modulator) (h1 : APFPaper5.K1.SideAndRing.held (readsCell z1))
    (h2 : APFPaper5.K1.SideAndRing.held (readsCell z2)) :
    numOfTwo (knockIn cellIn z1) (knockIn cellIn z2) =
      APFPaper6.TurnRule3.turnInPlace ⟨0, 1, 0, 0⟩ (numOfTwo z1 z2) := by
  obtain ⟨_, a3, a7⟩ :=
    APFMark.Inside.with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs z1 h1
  obtain ⟨_, b3, b7⟩ :=
    APFMark.Inside.with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs z2 h2
  unfold numOfTwo
  rw [a3, a7, b3, b7, the_whole_sign_of_a_value_turned_over_is_the_whole_sign_reversed,
    the_whole_sign_of_a_value_turned_over_is_the_whole_sign_reversed]
  ext <;> simp [APFPaper6.TurnRule3.turnInPlace, APFPaper6.TurnRule3.qmul]

/-- A knock of the first modulator alone turns the first part a quarter and leaves the second; a
knock of the second alone turns the second and leaves the first. -/
theorem with_the_ring_settled_a_knock_of_one_modulator_alone_turns_one_part_and_leaves_the_other
    (z1 z2 : St modulator) :
    (APFPaper5.K1.SideAndRing.held (readsCell z1) →
        numOfTwo (knockIn cellIn z1) z2 =
          ⟨-(numOfTwo z1 z2).x, (numOfTwo z1 z2).r, (numOfTwo z1 z2).y, (numOfTwo z1 z2).z⟩) ∧
      (APFPaper5.K1.SideAndRing.held (readsCell z2) →
        numOfTwo z1 (knockIn cellIn z2) =
          ⟨(numOfTwo z1 z2).r, (numOfTwo z1 z2).x, -(numOfTwo z1 z2).z, (numOfTwo z1 z2).y⟩) := by
  refine ⟨fun h1 => ?_, fun h2 => ?_⟩
  · obtain ⟨_, a3, a7⟩ :=
      APFMark.Inside.with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs z1 h1
    unfold numOfTwo
    rw [a3, a7, the_whole_sign_of_a_value_turned_over_is_the_whole_sign_reversed]
  · obtain ⟨_, b3, b7⟩ :=
      APFMark.Inside.with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs z2 h2
    unfold numOfTwo
    rw [b3, b7, the_whole_sign_of_a_value_turned_over_is_the_whole_sign_reversed]

/-- The same knock of both, for the pattern on the first axis, is the grid world's common turn: every
number multiplied by the unit on the far side. -/
theorem with_the_rings_settled_a_knock_of_both_modulators_is_the_grid_worlds_common_turn
    (z1 z2 : St modulator) (h1 : APFPaper5.K1.SideAndRing.held (readsCell z1))
    (h2 : APFPaper5.K1.SideAndRing.held (readsCell z2)) :
    APFPaper6.TurnRule3.onFirstAxis (numOfTwo (knockIn cellIn z1) (knockIn cellIn z2)).r
        (numOfTwo (knockIn cellIn z1) (knockIn cellIn z2)).x
        (numOfTwo (knockIn cellIn z1) (knockIn cellIn z2)).y
        (numOfTwo (knockIn cellIn z1) (knockIn cellIn z2)).z =
      APFPaper6.TurnRule3.h6rmul
        (APFPaper6.TurnRule3.onFirstAxis (numOfTwo z1 z2).r (numOfTwo z1 z2).x (numOfTwo z1 z2).y
          (numOfTwo z1 z2).z) ⟨0, 1, 0, 0⟩ := by
  rw [with_the_rings_settled_a_knock_of_both_modulators_is_the_turn_in_place_by_the_unit z1 z2 h1 h2]
  have hr : (APFPaper6.TurnRule3.turnInPlace ⟨0, 1, 0, 0⟩ (numOfTwo z1 z2)).r =
      -(numOfTwo z1 z2).x := by
    simp [APFPaper6.TurnRule3.turnInPlace, APFPaper6.TurnRule3.qmul]
  have hx : (APFPaper6.TurnRule3.turnInPlace ⟨0, 1, 0, 0⟩ (numOfTwo z1 z2)).x =
      (numOfTwo z1 z2).r := by
    simp [APFPaper6.TurnRule3.turnInPlace, APFPaper6.TurnRule3.qmul]
  have hy : (APFPaper6.TurnRule3.turnInPlace ⟨0, 1, 0, 0⟩ (numOfTwo z1 z2)).y =
      -(numOfTwo z1 z2).z := by
    simp [APFPaper6.TurnRule3.turnInPlace, APFPaper6.TurnRule3.qmul]
  have hz : (APFPaper6.TurnRule3.turnInPlace ⟨0, 1, 0, 0⟩ (numOfTwo z1 z2)).z =
      (numOfTwo z1 z2).y := by
    simp [APFPaper6.TurnRule3.turnInPlace, APFPaper6.TurnRule3.qmul]
  rw [hr, hx, hy, hz]
  exact (APFPaper6.TurnRule3.a_common_quarter_turn_is_the_quarter_turn_of_the_carrier
    (numOfTwo z1 z2).r (numOfTwo z1 z2).x (numOfTwo z1 z2).y (numOfTwo z1 z2).z).2.2

/-- The common turn by the unit passes through every table of the rule and keeps every weight. -/
theorem the_common_turn_by_the_unit_passes_through_every_table_of_the_rule_and_keeps_every_weight
    (x : APFPaper6.TurnRule3.Headings6) :
    APFPaper6.TurnRule3.tableStep3N (APFPaper6.TurnRule3.h6rmul x ⟨0, 1, 0, 0⟩) =
        APFPaper6.TurnRule3.h6rmul (APFPaper6.TurnRule3.tableStep3N x) ⟨0, 1, 0, 0⟩ ∧
      APFPaper6.TurnRule3.tableStep3P (APFPaper6.TurnRule3.h6rmul x ⟨0, 1, 0, 0⟩) =
        APFPaper6.TurnRule3.h6rmul (APFPaper6.TurnRule3.tableStep3P x) ⟨0, 1, 0, 0⟩ ∧
      APFPaper6.TurnRule3.h6weight (APFPaper6.TurnRule3.h6rmul x ⟨0, 1, 0, 0⟩) =
        APFPaper6.TurnRule3.h6weight x := by
  have ht := APFPaper6.TurnRule3.a_common_turn_passes_through_every_table x ⟨0, 1, 0, 0⟩
  have hw := APFPaper6.TurnRule3.a_common_turn_multiplies_every_weight x ⟨0, 1, 0, 0⟩
  refine ⟨ht.1, ht.2, ?_⟩
  rw [hw]
  simp [APFPaper6.TurnRule3.weight]

/-! ## The sides of the place, and a gain -/

/-- Both sides of the place are open, and each part has weight two. -/
theorem both_sides_of_the_place_two_modulators_read_as_are_open_and_each_part_has_weight_two
    (z1 z2 : St modulator) :
    APFPaper6.MarkWorld.SideOpen true (numOfTwo z1 z2) ∧
      APFPaper6.MarkWorld.SideOpen false (numOfTwo z1 z2) ∧
      APFPaper6.TurnRule3.weight (APFPaper6.MarkWorld.partOn true (numOfTwo z1 z2)) = 2 ∧
      APFPaper6.TurnRule3.weight (APFPaper6.MarkWorld.partOn false (numOfTwo z1 z2)) = 2 := by
  have s1 := a_whole_sign_is_not_nought_and_its_square_is_one ((readsCell z1).2 3)
  have s2 := a_whole_sign_is_not_nought_and_its_square_is_one ((readsCell z1).2 7)
  have s3 := a_whole_sign_is_not_nought_and_its_square_is_one ((readsCell z2).2 3)
  have s4 := a_whole_sign_is_not_nought_and_its_square_is_one ((readsCell z2).2 7)
  refine ⟨Or.inl s1.1, Or.inl s3.1, ?_, ?_⟩
  · show signZ ((readsCell z1).2 3) ^ 2 + signZ ((readsCell z1).2 7) ^ 2 + (0 : ℤ) ^ 2 + (0 : ℤ) ^ 2 = 2
    rw [s1.2, s2.2]
    norm_num
  · show (0 : ℤ) ^ 2 + (0 : ℤ) ^ 2 + signZ ((readsCell z2).2 3) ^ 2 + signZ ((readsCell z2).2 7) ^ 2 = 2
    rw [s3.2, s4.2]
    norm_num

/-- In the mark world of 2026-11-20, with the number two modulators read as at the place: a gain of
either side can follow, and after it that side can be gained again and the other cannot. -/
theorem in_the_mark_world_a_gain_of_either_side_can_follow_two_modulators_and_then_only_that_side
    (z1 z2 : St modulator) (g : Fin 3) (rec : APFPaper6.MarkWorld.Rc → Bool) (s : Bool) :
    APFPaper6.MarkWorld.InClass g (rec, numOfTwo z1 z2) (APFPaper6.MarkWorld.gain g s) ∧
      APFPaper6.MarkWorld.InClass g (APFPaper6.MarkWorld.made g s (rec, numOfTwo z1 z2))
        (APFPaper6.MarkWorld.gain g s) ∧
      ¬ APFPaper6.MarkWorld.InClass g (APFPaper6.MarkWorld.made g s (rec, numOfTwo z1 z2))
        (APFPaper6.MarkWorld.gain g (!s)) := by
  have ho := both_sides_of_the_place_two_modulators_read_as_are_open_and_each_part_has_weight_two z1 z2
  have hs : APFPaper6.MarkWorld.SideOpen s (numOfTwo z1 z2) := by
    cases s
    · exact ho.2.1
    · exact ho.1
  have h2 :=
    APFPaper6.MarkWorld.after_a_gain_that_side_can_be_gained_again_and_the_other_cannot g s
      (rec, numOfTwo z1 z2) hs
  exact ⟨(APFPaper6.MarkWorld.a_side_can_be_gained_iff g s (rec, numOfTwo z1 z2)).2 hs, h2.1, h2.2⟩

/-- A gain of the first side leaves the first modulator alone, and a gain of the second side leaves
the second. -/
theorem a_gain_of_a_side_keeps_one_modulator_and_drops_the_other (z1 z2 : St modulator) :
    APFPaper6.MarkWorld.partOn true (numOfTwo z1 z2) = numOfOne z1 ∧
      APFPaper6.MarkWorld.partOn false (numOfTwo z1 z2) =
        ⟨0, 0, signZ ((readsCell z2).2 3), signZ ((readsCell z2).2 7)⟩ :=
  ⟨rfl, rfl⟩

/-- What the dropped modulator did before the gain leaves no trace after it. -/
theorem what_the_dropped_modulator_did_leaves_no_trace_after_the_gain (z1 z2 z2' : St modulator) :
    APFPaper6.MarkWorld.partOn true (numOfTwo z1 z2) =
        APFPaper6.MarkWorld.partOn true (numOfTwo z1 z2') ∧
      APFPaper6.MarkWorld.partOn false (numOfTwo z2 z1) =
        APFPaper6.MarkWorld.partOn false (numOfTwo z2' z1) :=
  ⟨rfl, rfl⟩

/-- A knock of the kept modulator before the gain is the turn in place, by the unit, of what the gain
leaves; and what is left stays wholly on its side. -/
theorem a_knock_of_the_kept_modulator_turns_what_the_gain_leaves_and_it_stays_on_its_side
    (z1 z2 : St modulator) (h1 : APFPaper5.K1.SideAndRing.held (readsCell z1)) :
    APFPaper6.MarkWorld.partOn true (numOfTwo (knockIn cellIn z1) z2) =
        APFPaper6.TurnRule3.turnInPlace ⟨0, 1, 0, 0⟩
          (APFPaper6.MarkWorld.partOn true (numOfTwo z1 z2)) ∧
      APFPaper6.MarkWorld.SideOpen true
        (APFPaper6.MarkWorld.partOn true (numOfTwo (knockIn cellIn z1) z2)) ∧
      ¬ APFPaper6.MarkWorld.SideOpen false
        (APFPaper6.MarkWorld.partOn true (numOfTwo (knockIn cellIn z1) z2)) := by
  have ho :=
    both_sides_of_the_place_two_modulators_read_as_are_open_and_each_part_has_weight_two
      (knockIn cellIn z1) z2
  have hside := APFPaper6.MarkWorld.at_a_marks_own_place_one_side_only true
    (numOfTwo (knockIn cellIn z1) z2) ho.1
  refine ⟨?_, hside.1, hside.2⟩
  rw [(with_the_ring_settled_a_knock_of_one_modulator_alone_turns_one_part_and_leaves_the_other z1
    z2).1 h1]
  ext <;> simp [APFPaper6.MarkWorld.partOn, APFPaper6.TurnRule3.turnInPlace,
    APFPaper6.TurnRule3.qmul]

/-! ## In one context of the worlds of arrangements -/

/-- In one context, with both parts settled, a knock of each place is the turn in place by the
unit of the number the two parts read as. -/
theorem in_one_context_a_knock_of_each_place_is_the_turn_in_place_by_the_unit
    (z : St twoModulators) (h1 : APFPaper5.K1.SideAndRing.held (readsCell (firstOf z)))
    (h2 : APFPaper5.K1.SideAndRing.held (readsCell (secondOf z))) :
    numOfTwo (firstOf (knockFirst (knockSecond z))) (secondOf (knockFirst (knockSecond z))) =
      APFPaper6.TurnRule3.turnInPlace ⟨0, 1, 0, 0⟩ (numOfTwo (firstOf z) (secondOf z)) := by
  have h := the_two_parts_after_knocks_of_both_places 1 1 z
  have e1 : firstOf (knockFirst (knockSecond z)) = knockIn cellIn (firstOf z) := h.1
  have e2 : secondOf (knockFirst (knockSecond z)) = knockIn cellIn (secondOf z) := h.2
  rw [e1, e2]
  exact with_the_rings_settled_a_knock_of_both_modulators_is_the_turn_in_place_by_the_unit _ _ h1 h2

end APFMark.Wired
