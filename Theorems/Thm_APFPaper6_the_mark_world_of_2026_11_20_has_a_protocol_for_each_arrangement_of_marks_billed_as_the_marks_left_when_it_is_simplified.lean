/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-25; not gated, not reviewed)
name: APFPaper6_the_mark_world_of_2026_11_20_has_a_protocol_for_each_arrangement_of_marks_billed_as_the_marks_left_when_it_is_simplified
title: The mark world of 2026-11-20, which meets the eight declared forms, has at each context a protocol for each arrangement of Spencer-Brown's marks; it keeps as many records as marks are left when the arrangement is simplified, and is billed that number
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's direction of 2026-11-25, 19:54 Pacific time ("Yes, let’s take that up and then plan
 to return to this with its lessons in hand"). Def_APFPaper6_MarkWorldProtocolOfAnArrangement. This seat's
 theorem file of 2026-11-20 on the mark world and the eight declared forms. The theorem file of today on
 the marks drawn. FOUNDATION_INPUTS is consumed only through the theorem of 2026-11-20 that this file
 restates; no declared form is used anew.
consumes_inputs: none anew.
named_hypotheses: none.
statement: (the_protocol_of_an_arrangement_keeps_as_many_records_as_marks_are_left_when_it_is_simplified)
 (arrangements_with_one_value_have_one_protocol)
 (arrangements_that_simplify_to_one_another_have_one_protocol)
 (the_protocol_of_an_arrangement_is_billed_the_marks_left_and_no_more_than_the_marks_drawn)
 (the_mark_world_with_a_protocol_for_each_arrangement_meets_the_eight_declared_forms) the theorem of
 2026-11-20 restated beside the first of these.
reading: the world of 2026-11-20 already meets the eight declared forms. It was not typed on the
 archive's arrangements. This file ties the two by a typing choice. It is a tie, not a world built of
 arrangements: the states, the distinctions and the continuation words are still those of 2026-11-20.
not_claimed: that a process of the inputs is an arrangement of marks; that the world's states or
 distinctions are arrangements; that the marks which cancel in simplifying are or are not billed; that a
 mark has one record; anything about the forms proposed for B06 after the eight; that any input is
 derived from the mark.
-/
import Definitions.Def_APFPaper6_MarkWorldProtocolOfAnArrangement
import Theorems.Thm_APFPaper6_the_mark_world_meets_the_eight_declared_forms
import Theorems.Thm_APFMark_a_step_with_no_mark_changes_no_value_the_least_marks_for_a_value_are_at_the_simple_expression_and_erasing_takes_two_marks

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.MarkWorld

theorem the_protocol_of_an_arrangement_keeps_as_many_records_as_marks_are_left_when_it_is_simplified
    (g : Fin 3) (a : LawsOfForm.Form) :
    (keptP g (protocolOfArrangement g a)).card =
      APFMark.marksDrawn (LawsOfForm.normal (LawsOfForm.value a)) := by
  unfold protocolOfArrangement
  rw [what_a_reading_protocol_keeps]
  cases hv : LawsOfForm.value a <;>
    simp [LawsOfForm.normal, LawsOfForm.marked, APFMark.marksDrawn]

theorem arrangements_with_one_value_have_one_protocol (g : Fin 3) (a b : LawsOfForm.Form)
    (h : LawsOfForm.value a = LawsOfForm.value b) :
    protocolOfArrangement g a = protocolOfArrangement g b := by
  unfold protocolOfArrangement
  rw [h]

theorem arrangements_that_simplify_to_one_another_have_one_protocol (g : Fin 3)
    (a b : LawsOfForm.Form) (h : LawsOfForm.Simplifies a b) :
    protocolOfArrangement g a = protocolOfArrangement g b :=
  arrangements_with_one_value_have_one_protocol g a b (APFMark.simplifying_changes_no_value h)

theorem the_protocol_of_an_arrangement_is_billed_the_marks_left_and_no_more_than_the_marks_drawn
    (g : Fin 3) (a : LawsOfForm.Form) :
    ((calibration g (wholeRes g (protocolOfArrangement g a)) : NNReal) : ℝ) =
        (APFMark.marksDrawn (LawsOfForm.normal (LawsOfForm.value a)) : ℝ) ∧
      APFMark.marksDrawn (LawsOfForm.normal (LawsOfForm.value a)) ≤ APFMark.marksDrawn a := by
  refine ⟨?_, (APFMark.the_least_marks_for_each_value a).1⟩
  rw [the_bill_is_the_number_of_records_kept,
    the_protocol_of_an_arrangement_keeps_as_many_records_as_marks_are_left_when_it_is_simplified]

theorem the_mark_world_with_a_protocol_for_each_arrangement_meets_the_eight_declared_forms :
    EightHold each_distinction_respects ∧
      ∀ (g : Fin 3) (a : LawsOfForm.Form),
        (keptP g (protocolOfArrangement g a)).card =
          APFMark.marksDrawn (LawsOfForm.normal (LawsOfForm.value a)) :=
  ⟨the_mark_world_meets_the_eight_declared_forms,
    the_protocol_of_an_arrangement_keeps_as_many_records_as_marks_are_left_when_it_is_simplified⟩

end APFPaper6.MarkWorld
