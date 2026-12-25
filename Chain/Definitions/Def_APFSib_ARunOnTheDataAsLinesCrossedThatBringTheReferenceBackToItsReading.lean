/-
name: APFSib_ARunOnTheDataAsLinesCrossedThatBringTheReferenceBackToItsReading
title: A run on the data as lines crossed that bring the reference back to its reading
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: Settled', data, crossed, DoesOnData, refOf, DataRun, restAt, nothing, ownLine, MarksAll. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_one_loop_from_the_seat_with_one_close_reads_every_runs_effect_at_every_single_preparations_state
import Theorems.Thm_APFSib_K1s_end_on_tallies_the_score_read_from_tallies_numbers_meets_K1s_three_hypotheses_and_linearizes_the_occupants_score_of_a_completed_word_no_twoEnded_or_state
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_which_closed_experiments_count_and_the_score_of_a_family_of_them_is_its_bill_less_half_of_the_whole
import Definitions.Def_APFSib_WhatADrawnFormReadsAndTheRingMovesARunOfCrossingsMakesOnItWithTheTwoMovers
import Definitions.Def_APFSib_TheOccupantWhoseEveryHoldIsARunOfCrossingsOfOneFormDrawnInMarksStartedSettled
import Definitions.Def_APFSib_AHopFromOnePlaceToAnotherAndWhatItIsForAQuestionToTellHowASetOfRingsStands
import Definitions.Def_APFSib_AContextWithStatesRingsThatAreReadAndStepsAndItsHoldsAndWhenItIsOnePieceAndReached
import Definitions.Def_APFSib_TwoMembersOfAnyOneContextTogetherWithItsOwnHolds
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

/-- the settled forms of `n` data rings beside a reference ring -/
abbrev Settled' (n : ℕ) : Type := {x : Form (n + 1) 2 // Settled (twoMovers n) x}

/-- what the data rings read, against the reference -/
def data (x : Settled' n) : Outs n := readAgainst (reads x.1)

/-- crossings, one after another, the form let settle after each -/
def crossed (u : List (Name (n + 1) 2)) (x : Settled' n) : Settled' n := ⟨run (twoMovers n) u x.1, a_run_leaves_it_settled _ _ x.2⟩

/-- the crossings `u` do to the data what the run `w` of ring moves does -/
def DoesOnData (u : List (Name (n + 1) 2)) (w : List (RMove n)) : Prop := ∀ x : Settled' n, data (crossed u x) = doneTo (holdsOf w) (data x)

/-- what the reference ring reads -/
def refOf (x : Settled' n) : Out := outOf x.1 0

/-- **1. A run:** lines crossed, after which the reference ring reads what it read before, from whatever settled form they are crossed -/
structure DataRun (n : ℕ) where
  lines : List (Name (n + 1) 2)
  kept : ∀ x : Settled' n, refOf (crossed lines x) = refOf x

/-- a settled form for each list of outputs, the reference's first -/
def restAt (p : Fin (n + 1) → Out) : Settled' n := ⟨rest (twoMovers n) p, a_rest_is_settled _ _⟩

/-- cross nothing -/
def nothing : DataRun n := ⟨[], fun _ => rfl⟩

/-- **2. A data ring's own line,** crossed `k` times, knocks it `k` times and leaves the rest -/
def ownLine (r : Fin n) (k : ℕ) : List (Name (n + 1) 2) := List.replicate k (.inl r.succ)

/-- a test for each reading, as a run on the data, that brings every output of it to marked -/
def MarksAll (T : Outs n → DataRun n) : Prop := ∀ x : Settled' n, data (crossed (T (data x)).lines x) = fun _ => true

end APFSib.DrawnOccupant
