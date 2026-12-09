/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_a_turn_in_place_gives_a_one_heading_start_its_second_part
title: A turn in place, read in the K layer, is a map of held states that goes with the common turn, multiplies every cost and every number between two held states by one rate, and is undone by the turn with the mirror number; it takes the state with one component alone to any held state; and every number at a place is the turn in place of the one-heading number one
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 17:42 HST, to this seat's question "Shall I test it: type that a hold
 at one place gives a one-heading start its second part, keeps the weight and costs nothing?": "Yes".
 A direction; no ruling. Def_APFPaper6_ATurnInPlace (this pass), SUPPLIED.
 Thm_APFPaper6_a_place_is_a_two_component_carrier (pass 81), where a place is typed as a
 two-component carrier of the K layer and a number wholly on one heading is one component alone.
consumes_inputs: none.
statement: (a_turn_in_place_read_in_the_K_layer) the held state of a number turned in place by u
 is heldTurn, with the four parts of u, of the held state of the number.
 (a_turn_in_place_goes_with_the_common_turn) heldTurn after a common turn is the common turn after
 heldTurn.
 (a_turn_in_place_multiplies_every_cost_by_one_rate) the total cost after heldTurn is the total
 cost times the four squares of the turning number added.
 (a_turn_in_place_multiplies_the_number_between_two_held_states_by_one_rate) the number between two
 held states after one heldTurn is the number between them times that sum squared.
 (a_turn_in_place_is_undone_by_the_turn_with_the_mirror_number) heldTurn with the mirror number,
 after heldTurn, is the held state with every coordinate times that sum.
 (a_turn_in_place_takes_the_state_with_one_component_alone_to_any_held_state) for every held state
 there is a turning number whose heldTurn takes the state with first coordinate one and the rest
 nothing to it.
 (every_number_at_a_place_is_the_turn_in_place_of_the_one_heading_number_one) on the grid's own
 numbers: a number is the turn in place, by itself, of the number one.
 (a_turn_in_place_multiplies_the_weight) the weight of a number turned in place is the weight of
 the turning number times its own.
reading: a start with two parts at one place is a turn in place of a one-heading start. In the K
 layer that turn is a map of held states of the kind K3 works with: it goes with the common turn
 and keeps every cost and every number between held states, up to one rate, and it can be undone.
not_claimed: THAT A TURN IN PLACE IS A HOLD, or is admitted by the K layer or by the inputs: that it
 keeps no record is not typed, and nothing typed says which maps of held states are admitted. That
 it costs nothing: that would follow from B06's sentence only if it keeps no record. Which turning
 numbers occur: CONTINUITY is a hypothesis of the K layer. Why a start is turned as it is. Anything
 about a start spread over more than one place. That the rule on file is the ledger's rule. A
 chance. Born.
-/
import Definitions.Def_APFPaper6_ATurnInPlace
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule3
open APFPaper5.K3

theorem a_turn_in_place_read_in_the_K_layer (u q : Num4) :
    heldOfNum (turnInPlace u q) = heldTurn (u.r : ℝ) (u.x : ℝ) (u.y : ℝ) (u.z : ℝ) (heldOfNum q) := by
  ext <;> simp only [heldOfNum, turnInPlace, heldTurn, heldOf, qmul] <;> push_cast <;> ring

theorem a_turn_in_place_goes_with_the_common_turn (p0 p1 p2 p3 c s : ℝ) (h : Held2) :
    heldTurn p0 p1 p2 p3 (commonTurn c s h) = commonTurn c s (heldTurn p0 p1 p2 p3 h) := by
  ext <;> simp only [heldTurn, commonTurn] <;> ring

theorem a_turn_in_place_multiplies_every_cost_by_one_rate (p0 p1 p2 p3 : ℝ) (h : Held2) :
    totalCost (heldTurn p0 p1 p2 p3 h) = (p0 * p0 + p1 * p1 + p2 * p2 + p3 * p3) * totalCost h := by
  simp only [totalCost, recA, recB, heldTurn]
  ring

theorem a_turn_in_place_multiplies_the_number_between_two_held_states_by_one_rate
    (p0 p1 p2 p3 : ℝ) (h k : Held2) :
    overlap (heldTurn p0 p1 p2 p3 h) (heldTurn p0 p1 p2 p3 k) =
      (p0 * p0 + p1 * p1 + p2 * p2 + p3 * p3) * (p0 * p0 + p1 * p1 + p2 * p2 + p3 * p3) * overlap h k := by
  simp only [overlap, heldTurn]
  ring

theorem a_turn_in_place_is_undone_by_the_turn_with_the_mirror_number (p0 p1 p2 p3 : ℝ) (h : Held2) :
    heldTurn p0 (-p1) (-p2) (-p3) (heldTurn p0 p1 p2 p3 h) =
      ⟨(p0 * p0 + p1 * p1 + p2 * p2 + p3 * p3) * h.a1, (p0 * p0 + p1 * p1 + p2 * p2 + p3 * p3) * h.a2,
        (p0 * p0 + p1 * p1 + p2 * p2 + p3 * p3) * h.b1, (p0 * p0 + p1 * p1 + p2 * p2 + p3 * p3) * h.b2⟩ := by
  ext <;> simp only [heldTurn] <;> ring

theorem a_turn_in_place_takes_the_state_with_one_component_alone_to_any_held_state (h : Held2) :
    heldTurn h.a1 h.a2 h.b1 (-h.b2) ⟨1, 0, 0, 0⟩ = h := by
  ext <;> simp only [heldTurn] <;> ring

theorem every_number_at_a_place_is_the_turn_in_place_of_the_one_heading_number_one (q : Num4) :
    turnInPlace q ⟨1, 0, 0, 0⟩ = q := by
  ext <;> simp only [turnInPlace, qmul] <;> ring

theorem a_turn_in_place_multiplies_the_weight (u q : Num4) :
    weight (turnInPlace u q) = weight u * weight q := by
  simp only [turnInPlace, weight, qmul]
  ring

end APFPaper6.TurnRule3
