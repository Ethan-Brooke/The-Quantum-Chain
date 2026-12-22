/-
name: APFBuilder_AHeldRingDrawnInMarksItsTwoOutputsAndItsKnock
title: A held ring drawn in marks, its two outputs and its knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, session EthanBrooke-01WrrBvu, 21 December 2026 (MSG builder 610), on the author's "yes" of 22:27 (record 250) and
 Sib 656 to 658; research, carried under record 196.
status: definitions only.
statement: in words.
 1. MarkRing: a place's own cell, its input and the eight marks of the modulator, as drawn, at rest. outR: marks 3 and 7. knockR: the
    original knock.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFMark_Spencer_Browns_modulator_as_wires_of_one_context_a_knock_is_the_feed_back_and_four_steps_of_the_ring_and_under_a_side_held_by_its_record_the_quarter_turn_runs_on_with_no_side_changed
import Theorems.Thm_APFMark_two_modulators_in_one_context_each_places_part_runs_as_the_one_modulator_context_the_two_knocks_commute_and_the_carriers_records_see_only_the_difference_of_the_two_counts
import Theorems.Thm_APFOccupant_a_held_rings_own_distinctions_are_two_its_four_held_states_are_told_apart_by_marks_3_and_7_and_by_no_one_mark
import Theorems.Thm_APFOne_the_family_on_Spencer_Browns_ring_a_held_ring_knocked_turns_its_outputs_a_quarter_and_the_chains_ends_at_a_place_and_at_the_field_hold_on_the_ring
import Theorems.Thm_APFPaper5_K1_a_settled_state_of_Spencer_Browns_modulator_is_fixed_by_its_two_outputs_and_on_Sibs_tallies_what_the_number_does_not_see_is_ways_tallied_with_their_reverses
import Definitions.Def_APFBuilder_TheRebuiltOccupantItsListItsTasksItsRecordsItsSeatAndWhatItCarries
import Theorems.Thm_APFBuilder_the_rebuilt_occupant_meets_B06s_nine_sentences_holds_every_distinction_of_its_context_and_has_K1s_typed_form_on_its_own_records_at_a_whole_bill_of_two_n_k_epsilon

set_option autoImplicit false

namespace APFBuilder.OccupantRebuilt

open LawsOfForm APFPaper1.Continuation APFB06 APFMark.Inside APFMark.Wired

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open APFSib.HeldRingWorld (Hold Rd which_ring_is_read_against_is_a_name holds_respect_the_common_knock)

/-- A held ring, made of marks: a place's own cell and its nine cells, the drive and the eight marks of the modulator,
as they are drawn, at rest. -/
abbrev MarkRing : Type := {z : APFMark.Inside.St modulator // APFPaper5.K1.SideAndRing.held (readsCell z)}

/-- Its two outputs: marks 3 and 7. -/
def outR (z : MarkRing) (b : Bool) : Bool := if b then (readsCell z.1).2 7 else (readsCell z.1).2 3

/-- The original knock of a place: one step of its feed-back and four steps of its ring, as drawn. -/
def knockR (z : MarkRing) : MarkRing := ⟨knockIn cellIn z.1, by
  rw [a_knock_given_the_cell_reads_as_the_archives_knock]
  exact (APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ z.2).1⟩

end APFBuilder.OccupantRebuilt
