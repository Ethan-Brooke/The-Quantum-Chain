/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_a_number_at_a_place_as_two_arms_part_for_part_the_grids_turn_is_the_common_knock_and_the_turn_to_the_next_axis_the_meeting_and_parting_and_with_the_last_part_reversed_it_is_not
title: APFSib a number at a place as two arms part for part the grids turn is the common knock and the turn to
 the next axis the meeting and parting and with the last part reversed it is not
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The files imported below, and the author's word named in the page of 2026-12-03 that
 carries this file.
status: PROVED as stated, each theorem on the hypotheses it names. Built at this seat with no message. Nothing
 is derived from the inputs.
statement: in words. What it settles. The builder's library reads a number at a place in two ways: part for part
 (`heldOf`, `jointOf`, used for a joint of two ways) and with the last part reversed (`heldOfNum`, used for a
 turn in place). This file sets both against the two arms of the chain joined of this morning. Part for part.
 The turn in place by the grid's unit, which is the common quarter turn of a number, is the common knock. What a
 making leaves is one arm alone. The turn to the next axis is the meeting and parting after a knock of the
 second arm. The weight of a number is the total count of the weight over the arms. With the last part reversed.
 The same turn in place is a quarter on the first arm and the reverse quarter on the second, and a count at the
 meeting sees it. There the common knock is the product by the unit from the far side. The same is said in the K
 layer's own terms, of its common quarter turn. Which of the two the library's own meeting goes with, said with
 no reading at all. The turn in place by the grid's unit goes with the turn to the next axis and with what a
 making leaves, and no weight on a heading after that turn sees it. The product by the unit from the far side
 does not go with the turn to the next axis, and a weight on a heading after that turn sees it. So the turn that
 the library's own meeting does not see is the one that is the common knock when a number is read part for part.
 This is a dictionary between supplied things. It derives nothing on the far-end list.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ANumberAtAPlaceReadAsTwoArmsPartForPartAndReadWithItsLastPartReversed
import Definitions.Def_APFSib_TheMeetingAndPartingOfTwoArmsTheTotalCountOverTheArmsAndTotalsAddingAtTheMeetingAndParting
import Definitions.Def_APFPaper6_TwoWaysAtAPlace
import Definitions.Def_APFPaper6_ATurnInPlace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.NumberAsArms

open Matrix APFSib.ChainJoined APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.TwoWays

/-- The two readings are the library's two readings of a number as a held state of the K layer. -/
theorem the_two_readings_are_the_librarys_two_readings_of_a_number_as_a_held_state (q : Num4) :
    armsPlain q = ![(heldOf q.r q.x q.y q.z).a1, (heldOf q.r q.x q.y q.z).a2,
      (heldOf q.r q.x q.y q.z).b1, (heldOf q.r q.x q.y q.z).b2] ∧
    armsReversed q = ![(heldOfNum q).a1, (heldOfNum q).a2, (heldOfNum q).b1, (heldOfNum q).b2] := by
  constructor
  · funext i
    fin_cases i <;> simp [armsPlain, heldOf]
  · funext i
    fin_cases i <;> simp [armsReversed, heldOfNum, heldOf]

/-- Read part for part, the common quarter turn of a number is the common knock, and so is the turn in
place by the grid's unit. -/
theorem read_part_for_part_the_common_quarter_turn_and_the_turn_in_place_by_the_grids_unit_are_the_common_knock
    (q : Num4) :
    armsPlain (quarter q) = knockBoth *ᵥ armsPlain q ∧
    armsPlain (turnInPlace ⟨0, 1, 0, 0⟩ q) = knockBoth *ᵥ armsPlain q := by
  constructor
  · funext i
    fin_cases i <;>
      simp [armsPlain, quarter, knockBoth, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · funext i
    fin_cases i <;>
      simp [armsPlain, turnInPlace, qmul, knockBoth, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Read part for part, what a making leaves is one arm alone. -/
theorem read_part_for_part_what_a_making_leaves_is_one_arm_alone (q : Num4) :
    armsPlain (partOn true q) = onArm₁ *ᵥ armsPlain q ∧
    armsPlain (partOn false q) = onArm₂ *ᵥ armsPlain q := by
  constructor
  · funext i
    fin_cases i <;>
      simp [armsPlain, partOn, onArm₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · funext i
    fin_cases i <;>
      simp [armsPlain, partOn, onArm₂, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Read part for part, the turn to the next axis is the meeting and parting after a knock of the second
arm. -/
theorem read_part_for_part_the_turn_to_the_next_axis_is_the_meeting_and_parting_after_a_knock_of_the_second_arm
    (q : Num4) :
    armsPlain (relay q) = meetAndPart *ᵥ ((onArm₁ + knockBoth * onArm₂) *ᵥ armsPlain q) := by
  rw [Matrix.mulVec_mulVec]
  funext i
  fin_cases i <;>
    simp [armsPlain, relay, meetAndPart, onArm₁, onArm₂, knockBoth, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Matrix.mul_apply] <;> ring

/-- Read part for part, the weight of a number is the total count of the weight over the two arms. -/
theorem read_part_for_part_the_weight_of_a_number_is_the_total_count_of_the_weight_over_the_two_arms
    (q : Num4) :
    ((weight q : ℤ) : ℝ) = totalCount (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) (armsPlain q) := by
  simp only [weight, totalCount, arm₁, arm₂, armsPlain]
  push_cast
  ring

/-- Read with the last part reversed, the turn in place by the grid's unit is a quarter on the first arm
and the reverse quarter on the second. -/
theorem read_with_the_last_part_reversed_the_turn_in_place_by_the_grids_unit_is_a_quarter_on_the_first_arm_and_the_reverse_quarter_on_the_second
    (q : Num4) :
    armsReversed (turnInPlace ⟨0, 1, 0, 0⟩ q) =
      (knockBoth * onArm₁ - knockBoth * onArm₂) *ᵥ armsReversed q := by
  funext i
  fin_cases i <;>
    simp [armsReversed, turnInPlace, qmul, knockBoth, onArm₁, onArm₂, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Matrix.sub_apply]

/-- Read with the last part reversed, the common knock is the product by the unit from the far side. -/
theorem read_with_the_last_part_reversed_the_common_knock_is_the_product_by_the_unit_from_the_far_side
    (q : Num4) :
    armsReversed (qmul q ⟨0, 1, 0, 0⟩) = knockBoth *ᵥ armsReversed q := by
  funext i
  fin_cases i <;>
    simp [armsReversed, qmul, knockBoth, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- In the K layer's own terms. Its common quarter turn is the grid's turn of a number read part for part,
and is the product by the unit from the far side read with the last part reversed. -/
theorem the_K_layers_common_quarter_turn_is_the_grids_turn_read_part_for_part_and_the_far_side_product_read_with_the_last_part_reversed
    (q : Num4) :
    APFPaper5.K3.commonTurn 0 1 (heldOf q.r q.x q.y q.z) =
      heldOf (quarter q).r (quarter q).x (quarter q).y (quarter q).z ∧
    APFPaper5.K3.commonTurn 0 1 (heldOfNum q) = heldOfNum (qmul q ⟨0, 1, 0, 0⟩) := by
  constructor
  · ext <;> simp [APFPaper5.K3.commonTurn, heldOf, quarter]
  · ext <;> simp [APFPaper5.K3.commonTurn, heldOfNum, heldOf, qmul]

/-- Read with the last part reversed, a count at the meeting sees the turn in place by the grid's unit. -/
theorem read_with_the_last_part_reversed_a_count_at_the_meeting_sees_the_turn_in_place_by_the_grids_unit :
    ∃ q : Num4,
      (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) (meet (armsReversed (turnInPlace ⟨0, 1, 0, 0⟩ q))) ≠
      (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) (meet (armsReversed q)) := by
  refine ⟨⟨1, 0, 1, 0⟩, ?_⟩
  simp [meet, armsReversed, turnInPlace, qmul]

/-- With no reading: the turn in place by the grid's unit goes with the turn to the next axis and with
what a making leaves. -/
theorem the_turn_in_place_by_the_grids_unit_goes_with_the_turn_to_the_next_axis_and_with_what_a_making_leaves
    (q : Num4) (s : Bool) :
    relay (turnInPlace ⟨0, 1, 0, 0⟩ q) = turnInPlace ⟨0, 1, 0, 0⟩ (relay q) ∧
    partOn s (turnInPlace ⟨0, 1, 0, 0⟩ q) = turnInPlace ⟨0, 1, 0, 0⟩ (partOn s q) := by
  constructor
  · ext <;> simp [relay, turnInPlace, qmul] <;> ring
  · cases s <;> ext <;> simp [partOn, turnInPlace, qmul]

/-- With no reading: no weight on a heading after the turn to the next axis sees the turn in place by the
grid's unit. -/
theorem no_weight_on_a_heading_after_the_turn_to_the_next_axis_sees_the_turn_in_place_by_the_grids_unit
    (q : Num4) (s : Bool) :
    weight (partOn s (relay (turnInPlace ⟨0, 1, 0, 0⟩ q))) = weight (partOn s (relay q)) := by
  cases s <;> simp [weight, partOn, relay, turnInPlace, qmul] <;> ring

/-- With no reading: the product by the unit from the far side does not go with the turn to the next
axis, and a weight on a heading after that turn sees it. -/
theorem the_product_by_the_unit_from_the_far_side_does_not_go_with_the_turn_to_the_next_axis_and_a_weight_on_a_heading_after_that_turn_sees_it :
    ∃ q : Num4,
      relay (qmul q ⟨0, 1, 0, 0⟩) ≠ qmul (relay q) ⟨0, 1, 0, 0⟩ ∧
      weight (partOn true (relay (qmul q ⟨0, 1, 0, 0⟩))) ≠ weight (partOn true (relay q)) := by
  refine ⟨⟨1, 0, 0, 1⟩, ?_, ?_⟩
  · intro h
    have h2 := congrArg Num4.x h
    simp [relay, qmul] at h2
  · simp [weight, partOn, relay, qmul]

end APFSib.NumberAsArms
