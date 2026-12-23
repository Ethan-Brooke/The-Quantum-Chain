/-
name: APFSib_TheExchangeTheCrossingAndTheQuarterTurnOfTwoRingsAsRunsAndTheTwoOutputs
title: The exchange, the crossing and the quarter turn of two rings as runs, and the two outputs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet 4807034c6, 22 December 2026, on APF SEO 001, which the author asked her at 10:26 to discuss; research, not reviewed by the Auditor,
 carried under record 196.
status: definitions only.
statement: in words.
 1. swapRun, crossRun, turnRun: exchange the rings; exchange them and turn each right round; turn the second a quarter.
 2. ampZero, ampOne: half the sum and half the difference of the two rings' numbers.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ManyReadingsHeldSideBySideOnRingsOfTheirOwnAndTheOneRunThatDoesThemAll
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_every_merged_score_is_one_run_with_one_bill_when_the_members_are_held_side_by_side_on_rings_of_their_own

set_option autoImplicit false

namespace APFSib.WhichOutput

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose

/-- Exchange the two rings. -/
def swapRun : List (RMove 2) := [RMove.exch (Equiv.swap 0 1)]

/-- The crossing of APF SEO 001: exchange the two rings, then turn each right round. -/
def crossRun : List (RMove 2) :=
  [RMove.knock 1, RMove.knock 1, RMove.knock 0, RMove.knock 0, RMove.exch (Equiv.swap 0 1)]

/-- A quarter turn of the second ring. -/
def turnRun : List (RMove 2) := [RMove.knock 1]

/-- The two outputs' amplitudes, as APF SEO reads them: half the sum and half the difference of the rings' numbers. -/
noncomputable def ampZero (p : Outs 2) : ℂ := (phases p 0 + phases p 1) / 2

noncomputable def ampOne (p : Outs 2) : ℂ := (phases p 0 - phases p 1) / 2

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

end APFSib.WhichOutput
