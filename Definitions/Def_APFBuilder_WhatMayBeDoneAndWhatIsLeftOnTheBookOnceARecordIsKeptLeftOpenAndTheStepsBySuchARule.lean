/-
name: APFBuilder_WhatMayBeDoneAndWhatIsLeftOnTheBookOnceARecordIsKeptLeftOpenAndTheStepsBySuchARule
title: What may be done and what is left on the book once a record is kept, left open, and the steps by such a rule
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, the kept record, the five results proved with the rule left open (Closet builder/664), 23 December 2026. Research, carried under record 196. Definitions are placed apart from theorems.
status: definitions only.
statement: in words.
 Defined here: AfterARecord, stepSeen, stepAny, CtSeen, CtAny, theTrees. And the rule of the tree as one of them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_a_loop_is_one_closed_run_of_a_context_with_rings_for_each_member_and_that_run_walked_back_is_the_loop_walked_back
import Theorems.Thm_APFSib_each_score_of_a_test_with_a_preparation_is_the_bill_of_one_completed_run_on_the_occupants_own_context_less_half_of_the_whole_bill
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_which_closed_experiments_count_and_the_score_of_a_family_of_them_is_its_bill_less_half_of_the_whole
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_strong_equivalence_is_scoring_alike_and_a_congruence_and_completed_records_tell_apart_what_scores_do
import Theorems.Thm_APFSib_the_closing_theorem_on_the_rebuilt_occupant_Paper_5s_six_items_together_on_members_of_every_number_of_rings_with_the_share_of_whole_bills_as_the_trace_rule
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_one_loop_from_the_seat_with_one_close_reads_every_runs_effect_at_every_single_preparations_state
import Theorems.Thm_APFSib_K3_on_the_rebuilt_occupant_its_clauses_together_on_the_fragment_of_K1_and_K2_with_the_circle_read_to_any_fineness_as_a_closure
import Theorems.Thm_APFSib_K5_on_the_rebuilt_occupant_its_four_clauses_together_for_every_event_of_the_fragment_on_a_member_beside_a_reference_of_the_occupants_own_rings
import Theorems.Thm_APFSib_in_the_world_of_held_rings_what_can_follow_tells_each_reading_apart_and_does_not_tell_the_common_knock_and_a_word_costs_epsilon_for_each_reading_it_draws
import Theorems.Thm_APFBuilder_whatever_the_held_rings_are_made_of_what_can_follow_is_read_off_their_outputs_and_the_records_kept_and_the_common_knock_leaves_the_object_as_it_is
import Theorems.Thm_APFSib_K3_with_the_circle_exact_on_the_rebuilt_occupant_the_settled_families_of_loops_of_one_ring_are_SO2_and_the_other_clauses_together
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_with_each_question_carrying_its_own_fixed_reference_so_what_is_returned_is_of_the_merged_classes
import Theorems.Thm_APFSib_one_rings_signed_count_and_its_rate_of_change_settle_its_number_loops_turn_it_through_the_circle_to_any_fineness_and_a_later_test_sees_every_such_turn
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_the_certain_effect_what_is_returned_the_order_from_families_of_preparations_and_each_states_one_density
import Theorems.Thm_APFSib_K4_on_the_rebuilt_occupant_its_four_clauses_together_for_two_members_of_one_context_of_held_rings_read_against_ring_0
import Theorems.Thm_APFSib_a_question_of_one_member_asked_of_a_pair_is_answered_as_if_it_were_alone_and_nothing_done_to_the_other_member_changes_it

set_option autoImplicit false

namespace APFBuilder.AnyRule

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld APFBuilder.OccupantRebuilt

/-- **What becomes of a record once it is kept, left open.** `runs`: whether a hold may be done, when some records are kept. `left`: what is on the book after it.
`drew`: what is on the book after one more reading is drawn. Any of the three may be anything at all that is told by the book and by what is read. All that is asked is
that with nothing on the book every hold may be done, and keeps nothing. -/
class AfterARecord where
  runs : ∀ {g : ℕ}, Finset (Rd g) → Hold (g + 1) → Outs g → Prop
  left : ∀ {g : ℕ}, Finset (Rd g) → Hold (g + 1) → Outs g → Finset (Rd g)
  drew : ∀ {g : ℕ}, Finset (Rd g) → Rd g → Outs g → Finset (Rd g)
  free : ∀ {g : ℕ} (h : Hold (g + 1)) (r : Outs g), runs ∅ h r
  none : ∀ {g : ℕ} (h : Hold (g + 1)) (r : Outs g), left ∅ h r = ∅

section

variable [ru : AfterARecord]

/-- when a fragment runs, with only the outputs in view: a hold where the rule lets it, a drawing where the reading is marked -/
def stepSeen : (g h : ℕ) → Fr g h → St g → St h → Prop
  | _, _, Fr.hold h, x, y => y = (h.act x.1, ru.left x.2 h (readAgainst x.1)) ∧ ru.runs x.2 h (readAgainst x.1)
  | _, _, Fr.draw o, x, y => y = (x.1, ru.drew x.2 o (readAgainst x.1)) ∧ readAgainst x.1 o = true

/-- the same, whatever the held rings are made of -/
def stepAny (m : Made) : (g h : ℕ) → Fr g h → StM m g → StM m h → Prop
  | _, _, Fr.hold h, x, y => y = (m.act _ h x.1, ru.left x.2 h (readAgainst (m.outs _ x.1))) ∧ ru.runs x.2 h (readAgainst (m.outs _ x.1))
  | _, _, Fr.draw o, x, y => y = (x.1, ru.drew x.2 o (readAgainst (m.outs _ x.1))) ∧ readAgainst (m.outs _ x.1) o = true

/-- what can follow -/
abbrev CtSeen (eps : NNReal) (C : ℕ → NNReal) (g : ℕ) := Cont stepSeen resource (calibration eps) C g

abbrev CtAny (m : Made) (eps : NNReal) (C : ℕ → NNReal) (g : ℕ) := Cont (stepAny m) resource (calibration eps) C g

end

section

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2FixedClose

/-- **The tree's own rule is one of them:** a hold may be done where it changes no reading on the book, and nothing leaves the book. -/
@[reducible] def theTrees : AfterARecord where
  runs K h r := ∀ o ∈ K, readAgainst (h.act (place r)) o = r o
  left K _ _ := K
  drew K o _ := insert o K
  free _ _ := fun o ho => absurd ho (Finset.notMem_empty o)
  none _ _ := rfl

end

end APFBuilder.AnyRule
