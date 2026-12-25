/-
name: APFSib_The_drawn_example_and_the_sixteen_are_in_the_class_and_two_of_the_sixteen_side_by_side_are_in_it_though_they_cannot_test_every_state
title: The drawn example and the sixteen are in the class and two of the sixteen side by side are in it though they cannot test every state
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 So asking for a test of every reading would shut out a pair whose members both meet it.
 Proved here: the_drawn_example_is_in_it, the_sixteen_are_in_it, the_three_conditions_were_enough, the_third_condition_shuts_out_a_pair.
note: Sib 700, passed by Auditor 335. It is said of the states that the context can test, those from which a hold of its own leaves every output marked, and of states of one density, with merging and repetition allowed. The clauses on trials under a rule of the book are left out. A companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world: record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_The_closing_theorem_holds_for_every_context_with_the_common_knock_and_in_one_piece_on_the_states_that_it_can_test_with_its_own_runs_and_tests_and_bills
import Theorems.Thm_APFSib_Two_contexts_of_the_class_compose_by_the_whole_tensor_product_and_the_shares_multiply_and_K1_and_K5_and_the_closing_theorem_hold_for_the_class
import Theorems.Thm_APFSib_Two_rings_with_two_steps_and_only_sixteen_actions_are_one_piece_with_the_common_knock_and_tests_of_their_own_so_the_class_holds_more_than_the_drawn_example
import Definitions.Def_APFSib_TwoMembersTogetherAndWhatTheClosingTheoremSaysOfAContextOfTheClass
import Definitions.Def_APFSib_StatesOfBothAndQuestionsTogetherOfTwoContexts
import Definitions.Def_APFSib_TwoRingsWithTwoStepsAndNothingElse

set_option autoImplicit false

namespace APFSib.ItsOwnStates

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike through

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open APFSib.ClosingOnTheOccupant hiding share Question Asked Change paid sound fragment changes the_bills_say the_share_is_a_trace every_channel_is_approached every_measurement_is_approached every_change_is_a_channel the_far_end_as_ruled the_two_members_compose shares_of_each_multiply

open APFSib.EveryContext APFSib.AnyContext

open APFSib.DrawnOccupant (DataRun Settled' data testsOf they_test MarksAll settled_by_the_readings)

open APFSib.StandsFor (Own nothing words one_matrix own_of own_family words_there nothing_num sum_times one_effect effect_herm rests_goes_with_effects)

open scoped ComplexOrder

theorem the_drawn_example_is_in_it (n : ℕ) (hn : 0 < n) : InClass (DrawnOccupant.onTheData n) :=
  ⟨(APFSib.StandsFor.the_drawn_example_is_one n hn).knock, (APFSib.StandsFor.the_drawn_example_is_one n hn).onePiece⟩

theorem the_sixteen_are_in_it : InClass APFSib.StandsFor.sixteen := ⟨APFSib.StandsFor.sixteen_is_in_the_class.knock, APFSib.StandsFor.sixteen_is_in_the_class.onePiece⟩

/-- whatever met the three conditions meets the two -/
theorem the_three_conditions_were_enough {n : ℕ} {F : Context n} (c : APFSib.StandsFor.InClass F) : InClass F := ⟨c.knock, c.onePiece⟩

/-- **Two of the sixteen side by side are in the class, and they cannot test every state.** So the third condition shuts out a pair whose members both meet it -/
theorem the_third_condition_shuts_out_a_pair : InClass (sideBySide APFSib.StandsFor.sixteen APFSib.StandsFor.sixteen) ∧ ¬ APFSib.StandsFor.InClass (sideBySide APFSib.StandsFor.sixteen APFSib.StandsFor.sixteen) := by
  refine ⟨the_class_is_closed two_pos two_pos (any_two_are_members _ _) the_sixteen_are_in_it the_sixteen_are_in_it, fun c => ?_⟩
  obtain ⟨z, hz⟩ := some_state_is_not le_rfl le_rfl APFSib.StandsFor.sixteen APFSib.StandsFor.sixteen
  obtain ⟨T⟩ := c.tests
  exact hz ⟨T.test _, T.marks z⟩

end APFSib.ItsOwnStates
