/-
name: APFSib_EveryLineCrossedOnceAndTheExchangeMadeByTheTwoMovers
title: Every line crossed once and the exchange made by the two movers
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: everyLine, changeOver, oneOn, theExchange. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_ARunOnTheDataAsLinesCrossedThatBringTheReferenceBackToItsReading
import Definitions.Def_APFSib_TheMatrixOfARunOnTheDataAndRunsOneAfterAnotherAndTheRunsThatTest
import Theorems.Thm_APFSib_Lines_crossed_that_leave_the_reference_ring_reading_as_it_did_are_a_run_and_every_hold_of_the_data_is_had_by_one_and_equal_runs_leave_one_form_in_every_mark
import Theorems.Thm_APFSib_What_a_run_of_crossings_does_to_a_familys_number_is_one_matrix_that_the_crossings_settle_and_each_run_has_a_way_back_whose_matrix_is_the_adjoint

set_option autoImplicit false

namespace APFSib.DrawnOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFSib.TheMoverDrawn

variable {n : ℕ}

/-- every ring's own line crossed once, the reference's among them -/
def everyLine (n : ℕ) : List (Name (n + 1) 2) := (List.finRange (n + 1)).map Sum.inl

/-- the lines of the two movers -/
def changeOver (n : ℕ) : Name (n + 1) 2 := .inr 1

def oneOn (n : ℕ) : Name (n + 1) 2 := .inr 0

/-- and with the line that takes every ring one place on after it, it is one, on two data rings: their exchange -/
def theExchange : DataRun 2 := ⟨[changeOver 2, oneOn 2], fun x => by
  rw [refOf, outOf_crossed]
  show outOf x.1 (twoMovers 2 1 (twoMovers 2 0 0)) = _
  have : twoMovers 2 1 (twoMovers 2 0 0) = 0 := by decide
  rw [this]; rfl⟩

end APFSib.DrawnOccupant
