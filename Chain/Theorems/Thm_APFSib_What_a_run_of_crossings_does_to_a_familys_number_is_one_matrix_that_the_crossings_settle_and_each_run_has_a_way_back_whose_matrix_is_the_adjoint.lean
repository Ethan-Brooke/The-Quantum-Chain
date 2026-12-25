/-
name: APFSib_What_a_run_of_crossings_does_to_a_familys_number_is_one_matrix_that_the_crossings_settle_and_each_run_has_a_way_back_whose_matrix_is_the_adjoint
title: What a run of crossings does to a familys number is one matrix that the crossings settle and each run has a way back whose matrix is the adjoint
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 The run is that of the slice before. What a question is paid is read off the form: do the run, then the test, and look.
 Proved here: is_a_hold, DataRun.hold, DataRun.does, DataRun.mat_does, DataRun.mat_is_settled, DataRun.mat_of, every_run_is_crossed, mat_nothing, mat_andThen, every_run_goes_back, they_test, such_tests_are_drawn, what_is_read_at_the_end.
note: Research, carried under record 196. It stands under no end by itself. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheMatrixOfARunOnTheDataAndRunsOneAfterAnotherAndTheRunsThatTest
import Theorems.Thm_APFSib_Lines_crossed_that_leave_the_reference_ring_reading_as_it_did_are_a_run_and_every_hold_of_the_data_is_had_by_one_and_equal_runs_leave_one_form_in_every_mark
import Theorems.Thm_APFSib_On_the_form_drawn_in_marks_the_runs_of_crossings_do_to_the_outputs_just_what_record_193_says_holds_do_and_two_movers_reach_every_exchange_of_rings
import Theorems.Thm_APFSib_K1_to_K5_and_the_closing_theorem_hold_on_the_occupant_whose_rings_and_movers_are_both_drawn_in_marks_and_whose_every_hold_is_a_run_of_crossings
import Theorems.Thm_APFSib_A_hop_that_can_be_hopped_back_is_a_hold_and_some_hold_carries_across_from_a_set_of_rings_to_the_rest_exactly_when_some_question_tells_how_the_two_stand
import Theorems.Thm_APFSib_On_any_context_whatever_it_is_made_of_the_ends_hold_with_its_own_holds_exactly_when_it_is_one_piece_and_every_reading_can_be_reached
import Theorems.Thm_APFSib_In_any_context_that_is_one_piece_and_reached_its_two_members_compose_as_the_tree_has_it_with_the_holds_of_the_context_alone
import Definitions.Def_APFSib_ARunOnTheDataAsLinesCrossedThatBringTheReferenceBackToItsReading
import Definitions.Def_APFSib_WhatADrawnFormReadsAndTheRingMovesARunOfCrossingsMakesOnItWithTheTwoMovers
import Definitions.Def_APFSib_TheOccupantWhoseEveryHoldIsARunOfCrossingsOfOneFormDrawnInMarksStartedSettled
import Definitions.Def_APFSib_AHopFromOnePlaceToAnotherAndWhatItIsForAQuestionToTellHowASetOfRingsStands
import Definitions.Def_APFSib_AContextWithStatesRingsThatAreReadAndStepsAndItsHoldsAndWhenItIsOnePieceAndReached
import Definitions.Def_APFSib_TwoMembersOfAnyOneContextTogetherWithItsOwnHolds

set_option autoImplicit false

namespace APFSib.DrawnOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFSib.TheMoverDrawn

variable {n : ℕ}

/-- what does to the data as a run of ring moves does is a run on the data -/
theorem is_a_hold {u : List (Name (n + 1) 2)} {w : List (RMove n)} (h : DoesOnData u w) : APFSib.EveryContext.IsHold (onTheData n) (crossed u) := by
  obtain ⟨H, hH⟩ := a_word_is_one_hold w
  exact APFSib.EveryContext.what_rearranges_is_a_hold (onTheData n) H fun x => (h x).trans (hH _)

/-- **3. So a run is a hold:** it neither joins nor parts families whose data read alike, and it goes with the common knock of the data -/
theorem DataRun.hold (u : DataRun n) : APFSib.EveryContext.IsHold (onTheData n) (crossed u.lines) := by obtain ⟨_, h⟩ := u.ok; exact is_a_hold h

theorem DataRun.does (u : DataRun n) : DoesOnData u.lines u.word := u.ok.choose_spec

theorem DataRun.mat_does (u : DataRun n) (x : Settled' n) : phases (data (crossed u.lines x)) = u.mat *ᵥ phases (data x) := by
  rw [u.does x, a_run_does_what_its_matrix_does]; rfl

/-- the crossings settle the matrix -/
theorem DataRun.mat_is_settled (u : DataRun n) (M : Matrix (Fin n) (Fin n) ℂ) (h : ∀ x : Settled' n, phases (data (crossed u.lines x)) = M *ᵥ phases (data x)) : M = u.mat :=
  settled_by_the_readings _ _ fun o => by obtain ⟨x, rfl⟩ := data_reads_anything o; rw [← h, u.mat_does]

theorem DataRun.mat_of {u : DataRun n} {w : List (RMove n)} (h : DoesOnData u.lines w) : u.mat = ract w ∧ u.matZ = ractZ w :=
  ⟨one_matrix u.does h, one_matrixZ (one_matrix u.does h)⟩

/-- **2. Every run of ring moves on the data is a run of crossings.** -/
theorem every_run_is_crossed (w : List (RMove n)) : ∃ u : DataRun n, DoesOnData u.lines w ∧ u.mat = ract w ∧ u.matZ = ractZ w := by
  obtain ⟨u, hu, k⟩ := holds_on_the_data_are_crossed (holdsOf w)
  exact ⟨⟨u, k⟩, hu, DataRun.mat_of (u := ⟨u, k⟩) hu⟩

theorem mat_nothing : (nothing : DataRun n).mat = 1 ∧ (nothing : DataRun n).matZ = 1 :=
  DataRun.mat_of (u := nothing) (w := []) fun _ => rfl

theorem mat_andThen (u v : DataRun n) : (u.andThen v).mat = v.mat * u.mat ∧ (u.andThen v).matZ = v.matZ * u.matZ := by
  have := DataRun.mat_of (u := u.andThen v) (w := v.word ++ u.word) fun x => by
    show data (crossed (u.lines ++ v.lines) x) = _
    rw [crossed_append, v.does, u.does, holds_of_append, doneTo_append]
  rw [this.1, this.2, APFSib.K2Readout.ract_append, ractZ_append]; exact ⟨rfl, rfl⟩

/-- **3. Every run on the data has a run that takes it back.** It brings back every mark of the form, the reference's and the movers' among them, and its matrix is the adjoint. -/
theorem every_run_goes_back (u : DataRun n) : ∃ v : DataRun n, (∀ x : Settled' n, crossed v.lines (crossed u.lines x) = x ∧ crossed u.lines (crossed v.lines x) = x) ∧
    v.mat = u.matᴴ ∧ v.matZ = u.matZᴴ := by
  obtain ⟨v, hv⟩ := every_run_has_a_way_back (twoMovers n) (two_movers_reach_every_exchange n) u.lines
  have back : ∀ x : Settled' n, crossed v (crossed u.lines x) = x ∧ crossed u.lines (crossed v x) = x := fun x => ⟨Subtype.ext (hv x.1 x.2).1, Subtype.ext (hv x.1 x.2).2⟩
  have does : DoesOnData v (rwalkBack u.word) := fun x => by
    apply phases_tell
    rw [a_run_does_what_its_matrix_does]
    have a : phases (data x) = u.mat *ᵥ phases (data (crossed v x)) := by rw [← u.mat_does, (back x).2]
    rw [a, mulVec_mulVec, ← the_adjoint_of_a_runs_matrix_is_its_walk_back, DataRun.mat, ract_unitary, one_mulVec]
  have k : ∀ x : Settled' n, refOf (crossed v x) = refOf x := fun x => by rw [← u.kept (crossed v x), (back x).2]
  refine ⟨⟨v, k⟩, back, ?_⟩
  have m := DataRun.mat_of (u := ⟨v, k⟩) does
  rw [m.1, m.2, ← the_adjoint_of_a_runs_matrix_is_its_walk_back, ← the_adjoint_of_a_runs_map_is_its_walk_back]; exact ⟨rfl, rfl⟩

theorem they_test {T : Outs n → DataRun n} (h : MarksAll T) (o : Outs n) : Tests (testsOf T o) o := by
  obtain ⟨x, rfl⟩ := data_reads_anything o
  show doneTo (holdsOf (T (data x)).word) (data x) = _
  rw [← (T (data x)).does]; exact h x

theorem such_tests_are_drawn : ∃ T : Outs n → DataRun n, MarksAll T := by
  have one : ∀ o : Outs n, ∃ u : DataRun n, ∀ x : Settled' n, data x = o → data (crossed u.lines x) = fun _ => true := fun o => by
    obtain ⟨b, hb⟩ := APFSib.K2FixedClose.every_reading_is_prepared_by_a_run o
    obtain ⟨u, hu, m, _⟩ := every_run_is_crossed b
    obtain ⟨v, back, mv, _⟩ := every_run_goes_back u
    refine ⟨v, fun x hx => phases_tell _ _ ?_⟩
    have a : phases o = ract b *ᵥ phases (fun _ => true) := by rw [← a_run_does_what_its_matrix_does, hb]
    rw [v.mat_does, hx, mv, m, a, mulVec_mulVec, ract_unitary, one_mulVec]
  choose T hT using one
  exact ⟨T, fun x => hT _ x rfl⟩

/-- **4. What is paid is read off the form:** take a settled form for the preparation, do the run, do the test, and look at the data. -/
theorem what_is_read_at_the_end (T : Outs n → DataRun n) (u : DataRun n) (e : Outs n) (x : Settled' n) :
    doneTo (holdsOf u.word ++ testsOf T e) (data x) = data (crossed (u.lines ++ (T e).lines) x) := by
  rw [doneTo_append, crossed_append, (T e).does, u.does]; rfl

end APFSib.DrawnOccupant
