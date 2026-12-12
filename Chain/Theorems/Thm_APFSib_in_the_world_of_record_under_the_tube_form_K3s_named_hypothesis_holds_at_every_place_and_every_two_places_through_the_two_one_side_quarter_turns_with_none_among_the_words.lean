/-
APF Foundation Ledger — theorem node (Sib, 2026-12-03; master header 2026-12-10; not gated, not reviewed)
name: APFSib_in_the_world_of_record_under_the_tube_form_K3s_named_hypothesis_holds_at_every_place_and_every_two_places_through_the_two_one_side_quarter_turns_with_none_among_the_words
title: In the world of record under the tube form, K3's named hypothesis holds at every place and at every two places, through the two one-side quarter-turns, with no quarter-turn among the world's words
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, to Sib, 2026-12-03 06:45 Pacific: "Proceed". The builder's file of 27 November,
 Thm_APFOne_under_the_tube_form_the_common_quarter_turn_comes_from_six_ticks_read_back_to_either_side_so_clauses_4_and_21_hold_from_the_worlds_own_words:
 the quarter-turn is a real combination of the six ticks read back to each side and of the makings, and with the
 common quarter-turn left off the list the world's words generate every complex map of the joint. This file adds
 nothing to the world. It says the builder's result on the proposition named this morning.
status: Theorems about the SUPPLIED world of record under the tube form. No declared input is used. Nothing is
 derived from the inputs.
statement: in words. At every place, and with the first way at any place and the second at any place: the
 quarter-turn on the first way's side with the axis and the unit on the other side, and the same with the sides
 exchanged, both lie in the real algebra of the world's words read by makings, with the common quarter-turn
 left off the list. So K3's named hypothesis holds of that algebra's inclusion and the common quarter-turn.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_under_the_tube_form_clauses_9_11_and_30_to_32_at_every_place_and_every_two_places_and_clause_22_the_observable_action_is_faithful_up_to_a_common_factor
import Theorems.Thm_APFSib_J_module_closure_from_the_arms_two_represented_one_arm_quarter_turns_add_up_to_the_quarter_turn_and_one_so_K3s_named_hypothesis_holds_with_no_closure_premise

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid Matrix Complex APFSib.Place APFOne.TubeJoint APFOne.TubeWords
open APFSib.K3Cut

namespace APFSib.ClosureAtAPlace

/-- At every place the two one-side quarter-turns lie in the real algebra of the world's words. -/
theorem under_the_tube_form_at_every_place_the_two_one_side_quarter_turns_lie_in_the_real_algebra_of_the_worlds_words
    (p : V3) :
    quarterM * makingM true true + makingM true false ∈ Algebra.adjoin ℝ (atAPlaceTubeWords p) ∧
      makingM true true + quarterM * makingM true false ∈ Algebra.adjoin ℝ (atAPlaceTubeWords p) := by
  rw [under_the_tube_form_at_every_place_the_worlds_words_generate_every_complex_map_of_the_joint_with_no_quarter_turn p]
  exact ⟨Algebra.mem_top, Algebra.mem_top⟩

/-- So at every place K3's named hypothesis holds of that algebra and the common quarter-turn. -/
theorem under_the_tube_form_at_every_place_K3s_named_hypothesis_holds_through_the_two_one_side_quarter_turns
    (p : V3) :
    QuarterTurnOnAFaithfulImage (Algebra.adjoin ℝ (atAPlaceTubeWords p)).val.toRingHom quarterM := by
  obtain ⟨h1, h2⟩ :=
    under_the_tube_form_at_every_place_the_two_one_side_quarter_turns_lie_in_the_real_algebra_of_the_worlds_words p
  exact APFSib.ClosureFromArms.with_two_one_arm_quarter_turns_represented_the_named_hypothesis_holds_with_no_closure_premise
    (Algebra.adjoin ℝ (atAPlaceTubeWords p)).val.toRingHom Subtype.val_injective
    quarterM (makingM true true) (makingM true false) APFSib.Clause21.quarterM_sq
    (fun a => (APFSib.Clause21.quarterM_commutes _).eq) (APFOne.Buttons.the_sure_test_and_the_makings true).1
    ⟨_, h1⟩ ⟨_, h2⟩ rfl rfl

/-- At every two places the two one-side quarter-turns lie in the real algebra of the world's words. -/
theorem under_the_tube_form_at_every_two_places_the_two_one_side_quarter_turns_lie_in_the_real_algebra_of_the_worlds_words
    (p q : V3) :
    quarterM * makingM true true + makingM true false ∈ Algebra.adjoin ℝ (atTwoPlacesWords p q) ∧
      makingM true true + quarterM * makingM true false ∈ Algebra.adjoin ℝ (atTwoPlacesWords p q) := by
  rw [under_the_tube_form_at_every_two_places_the_worlds_words_generate_every_complex_map_of_the_joint_with_no_quarter_turn p q]
  exact ⟨Algebra.mem_top, Algebra.mem_top⟩

/-- So at every two places K3's named hypothesis holds of that algebra and the common quarter-turn. -/
theorem under_the_tube_form_at_every_two_places_K3s_named_hypothesis_holds_through_the_two_one_side_quarter_turns
    (p q : V3) :
    QuarterTurnOnAFaithfulImage (Algebra.adjoin ℝ (atTwoPlacesWords p q)).val.toRingHom quarterM := by
  obtain ⟨h1, h2⟩ :=
    under_the_tube_form_at_every_two_places_the_two_one_side_quarter_turns_lie_in_the_real_algebra_of_the_worlds_words p q
  exact APFSib.ClosureFromArms.with_two_one_arm_quarter_turns_represented_the_named_hypothesis_holds_with_no_closure_premise
    (Algebra.adjoin ℝ (atTwoPlacesWords p q)).val.toRingHom Subtype.val_injective
    quarterM (makingM true true) (makingM true false) APFSib.Clause21.quarterM_sq
    (fun a => (APFSib.Clause21.quarterM_commutes _).eq) (APFOne.Buttons.the_sure_test_and_the_makings true).1
    ⟨_, h1⟩ ⟨_, h2⟩ rfl rfl

end APFSib.ClosureAtAPlace
