/-
name: APFSib_TheMatrixOfARunOnTheDataAndRunsOneAfterAnotherAndTheRunsThatTest
title: The matrix of a run on the data and runs one after another and the runs that test
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: onTheData, DataRun.word, DataRun.mat, DataRun.matZ, DataRun.andThen, own, testsOf. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_one_loop_from_the_seat_with_one_close_reads_every_runs_effect_at_every_single_preparations_state
import Theorems.Thm_APFSib_K1s_end_on_tallies_the_score_read_from_tallies_numbers_meets_K1s_three_hypotheses_and_linearizes_the_occupants_score_of_a_completed_word_no_twoEnded_or_state
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_which_closed_experiments_count_and_the_score_of_a_family_of_them_is_its_bill_less_half_of_the_whole
import Definitions.Def_APFSib_ARunOnTheDataAsLinesCrossedThatBringTheReferenceBackToItsReading
import Definitions.Def_APFSib_WhatADrawnFormReadsAndTheRingMovesARunOfCrossingsMakesOnItWithTheTwoMovers
import Definitions.Def_APFSib_TheOccupantWhoseEveryHoldIsARunOfCrossingsOfOneFormDrawnInMarksStartedSettled
import Definitions.Def_APFSib_AHopFromOnePlaceToAnotherAndWhatItIsForAQuestionToTellHowASetOfRingsStands
import Definitions.Def_APFSib_AContextWithStatesRingsThatAreReadAndStepsAndItsHoldsAndWhenItIsOnePieceAndReached
import Definitions.Def_APFSib_TwoMembersOfAnyOneContextTogetherWithItsOwnHolds
import Theorems.Thm_APFSib_Lines_crossed_that_leave_the_reference_ring_reading_as_it_did_are_a_run_and_every_hold_of_the_data_is_had_by_one_and_equal_runs_leave_one_form_in_every_mark
import Theorems.Thm_APFSib_On_the_form_drawn_in_marks_the_runs_of_crossings_do_to_the_outputs_just_what_record_193_says_holds_do_and_two_movers_reach_every_exchange_of_rings
import Theorems.Thm_APFSib_K1_to_K5_and_the_closing_theorem_hold_on_the_occupant_whose_rings_and_movers_are_both_drawn_in_marks_and_whose_every_hold_is_a_run_of_crossings
import Theorems.Thm_APFSib_A_hop_that_can_be_hopped_back_is_a_hold_and_some_hold_carries_across_from_a_set_of_rings_to_the_rest_exactly_when_some_question_tells_how_the_two_stand
import Theorems.Thm_APFSib_On_any_context_whatever_it_is_made_of_the_ends_hold_with_its_own_holds_exactly_when_it_is_one_piece_and_every_reading_can_be_reached
import Theorems.Thm_APFSib_In_any_context_that_is_one_piece_and_reached_its_two_members_compose_as_the_tree_has_it_with_the_holds_of_the_context_alone

set_option autoImplicit false

namespace APFSib.DrawnOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFSib.TheMoverDrawn

variable {n : ℕ}

/-- the settled forms, as a context: what is read is the data, and a step is to cross one line -/
def onTheData (n : ℕ) : APFSib.EveryContext.Context n where
  X := Settled' n
  reads := data
  every := data_reads_anything
  Step := Name (n + 1) 2
  does ℓ x := crossed [ℓ] x

/-- which run of ring moves -/
noncomputable def DataRun.word (u : DataRun n) : List (RMove n) := u.ok.choose

/-- **3. What a run on the data does to a family's number,** as a matrix, and over the whole Gaussian numbers -/
noncomputable def DataRun.mat (u : DataRun n) : Matrix (Fin n) (Fin n) ℂ := ract u.word

noncomputable def DataRun.matZ (u : DataRun n) : Matrix (Fin n) (Fin n) GaussianInt := ractZ u.word

/-- one run, and then another -/
def DataRun.andThen (u v : DataRun n) : DataRun n := ⟨u.lines ++ v.lines, fun x => by rw [crossed_append, v.kept, u.kept]⟩

def own (r : Fin n) (k : ℕ) : DataRun n := ⟨ownLine r k, fun x => by
  rw [ownLine, show List.replicate k (Sum.inl r.succ : Name (n + 1) 2) = (List.replicate k r).map fun r => Sum.inl r.succ by simp]; exact data_lines_keep _ x⟩

/-- the same tests, as the results on the tree take them -/
noncomputable def testsOf (T : Outs n → DataRun n) : Outs n → List (Hold n) := fun o => holdsOf (T o).word

end APFSib.DrawnOccupant
