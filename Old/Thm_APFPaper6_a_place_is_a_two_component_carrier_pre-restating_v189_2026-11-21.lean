/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_a_place_is_a_two_component_carrier
title: A first pull-in from the K layer: the two-part number at a place of the grid world is a point of the K layer's carrier of two held components; its weight is the carrier's cost; the direction of its long wave is the mark direction; its pair number is the number between two held states; and a common turn is unseen
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_PlaceAsCarrier. From the K layer: coordinate_space_is_carrier
 (Thm_APFPaper5_K3_carrier_representation), number_between and mark_exclusive
 (Thm_APFPaper5_K3_marks_of_the_carrier), commonTurn_unseen (Thm_APFPaper5_K3_two_components). From the
 grid world: the_stripe_law_for_two_part_numbers (pass 74), qmul_weight (pass 61). The author's word of
 2026-11-19 19:09 HST ("Pro", read as "Proceed").
consumes_inputs: none.
statement: (the_real_numbers_at_a_place_are_a_two_component_carrier) four real coordinates, with the
 K layer's cross term of cost and its quarter turn, meet the K layer's checklist; this is the K layer's
 own theorem, cited. (the_weight_at_a_place_is_the_cost_of_the_carrier) the weight of a two-part number
 at a place is the total cost of the held state it is read as, and the cross term of its coordinates
 with themselves. (the_direction_of_a_long_wave_is_the_mark_direction) the mark direction of that held
 state is the direction of the number's long wave, read in the mark space.
 (the_reading_keeps_the_product_of_two_directions) that reading keeps the product of two directions.
 (a_number_wholly_on_one_heading_is_one_component_alone) a number wholly on one heading of the first
 axis has its wave along that axis one way, a number wholly on the other heading the other way, and the
 two have no number between them. (the_pair_number_at_a_place_is_the_number_between_two_held_states)
 the first two parts of the pair number of two such numbers, squared and added, are the K layer's
 number between the two held states, before dividing. (a_common_quarter_turn_is_the_quarter_turn_of_the_carrier)
 the carrier's quarter turn, the K layer's common turn by a quarter, and every number of the pattern
 multiplied on the far side by the unit of the first part, are one thing.
 (a_common_turn_passes_through_every_table) multiplying every number on the far side by one number passes
 through the table onto the next axis and the table onto the axis before.
 (a_common_turn_multiplies_every_weight) and it multiplies the weight by that number's weight.
reading: with these, the K layer's number_between, said of two places, is the grid world's stripe law;
 its mark_exclusive is the two headings of an axis; its commonTurn_unseen is the common turn of the grid
 world. The grid world's places are the points of the carrier with whole coordinates.
not_claimed: that the second coordinate of a component is its rate, as the K layer reads it: here it is
 the part a quarter of a common turn on, and no rate is shown. That an interface of the ledger is such
 a place. That the checklist is met by anything in whole numbers: it is said of real coordinates. Any
 declared input. That the reading chosen (first axis, these signs) is the only one.
-/
import Definitions.Def_APFPaper6_PlaceAsCarrier
import Theorems.Thm_APFPaper5_K3_carrier_representation
import Theorems.Thm_APFPaper5_K3_marks_of_the_carrier
import Theorems.Thm_APFPaper5_K3_two_components
import Theorems.Thm_APFPaper6_long_waves_under_the_one_axis_rule
import Theorems.Thm_APFPaper6_the_turn_rule_with_three_directions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

set_option autoImplicit false
namespace APFPaper6.TurnRule3

open APFPaper5.K3 (IsTwoComponentCarrier coordCross coordQuarter markDirection overlap totalCost recA
  recB crossRe crossIm commonTurn dot3)

theorem the_real_numbers_at_a_place_are_a_two_component_carrier :
    IsTwoComponentCarrier coordCross coordQuarter (1, 0, 0, 0) (0, 0, 1, 0) :=
  APFPaper5.K3.coordinate_space_is_carrier

theorem the_weight_at_a_place_is_the_cost_of_the_carrier (a b c d : ℤ) :
    ((h6weight (onFirstAxis a b c d) : ℤ) : ℝ) = totalCost (heldOf a b c d) ∧
      totalCost (heldOf a b c d) = coordCross (coordsOf a b c d) (coordsOf a b c d) := by
  constructor
  · simp only [h6weight, weight, onFirstAxis, totalCost, recA, recB, heldOf]
    push_cast
    ring
  · simp only [totalCost, recA, recB, heldOf, coordCross, coordsOf]
    ring

theorem the_direction_of_a_long_wave_is_the_mark_direction (a b c d : ℤ) :
    markDirection (heldOf a b c d) = dirOf (waveDir3 a b c d) := by
  apply APFPaper5.K3.V3.ext <;>
    simp only [markDirection, heldOf, dirOf, waveDir3, crossRe, crossIm, recA, recB] <;>
    push_cast <;> ring

theorem the_reading_keeps_the_product_of_two_directions (u v : V3) :
    dot3 (dirOf u) (dirOf v) = ((dot u v : ℤ) : ℝ) := by
  simp only [dot3, dirOf, dot]
  push_cast
  ring

theorem a_number_wholly_on_one_heading_is_one_component_alone (a b c d : ℤ) :
    waveDir3 a b 0 0 = ⟨a ^ 2 + b ^ 2, 0, 0⟩ ∧ waveDir3 0 0 c d = ⟨-(c ^ 2 + d ^ 2), 0, 0⟩ ∧
      overlap (heldOf a b 0 0) (heldOf 0 0 c d) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp only [waveDir3] <;> ring
  · ext <;> simp only [waveDir3] <;> ring
  · simp only [overlap, heldOf]
    push_cast
    ring

theorem the_pair_number_at_a_place_is_the_number_between_two_held_states (a b c d e f g h : ℤ) :
    (((h6pair (onFirstAxis a b c d) (onFirstAxis e f g h)).r ^ 2 +
        (h6pair (onFirstAxis a b c d) (onFirstAxis e f g h)).x ^ 2 : ℤ) : ℝ) =
      overlap (heldOf a b c d) (heldOf e f g h) := by
  simp only [h6pair, onFirstAxis, qmul, qconj, nadd, overlap, heldOf]
  push_cast
  ring

theorem a_common_quarter_turn_is_the_quarter_turn_of_the_carrier (a b c d : ℤ) :
    coordQuarter (coordsOf a b c d) = coordsOf (-b) a (-d) c ∧
      commonTurn 0 1 (heldOf a b c d) = heldOf (-b) a (-d) c ∧
      onFirstAxis (-b) a (-d) c = h6rmul (onFirstAxis a b c d) ⟨0, 1, 0, 0⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [coordQuarter, coordsOf]
    push_cast
    rfl
  · apply APFPaper5.K3.Held2.ext <;> simp only [commonTurn, heldOf] <;> push_cast <;> ring
  · ext <;> simp only [onFirstAxis, h6rmul, qmul] <;> ring

theorem a_common_turn_passes_through_every_table (x : Headings6) (u : Num4) :
    tableStep3N (h6rmul x u) = h6rmul (tableStep3N x) u ∧
      tableStep3P (h6rmul x u) = h6rmul (tableStep3P x) u := by
  constructor <;> ext <;> simp only [tableStep3N, tableStep3P, h6rmul, qmul, nadd] <;> ring

theorem a_common_turn_multiplies_every_weight (x : Headings6) (u : Num4) :
    h6weight (h6rmul x u) = h6weight x * weight u := by
  simp only [h6weight, h6rmul, qmul_weight]
  ring

end APFPaper6.TurnRule3
