/-
name: APFBuilder_HowBigAFamilysNumberIsAndWhatAnEventsBranchesAskAndTwoEventsWithNothingsBesideThem
title: How big a familys number is and what an events branches ask and two events with nothings beside them
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, session EthanBrooke-01WrrBvu, 25 December 2026, for the seven cases that fail in the book The Quantum Chain, stated as the pull-back seat asked (25 December, 18:07). Carried on the author's word of 25 December, 18:25 ("Yes"), given for when the Auditor had passed it. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: size, allAsk, firstBranch, withNothings, lopsided. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_AFormWithEveryDataRingKnockedTwiceAndAFamilyTestedByOneFormAndThreePagesOfTwoDataRings
import Theorems.Thm_APFBuilder_One_number_can_have_two_bills_and_more_asked_than_the_reference_goes_past_the_whole_and_below_nought_so_half_the_full_bill_is_taken_off_and_the_bound_on_runs_is_needed

set_option autoImplicit false

namespace APFSib.Lines

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike through

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K5OnTheOccupant APFSib.DrawnOccupant APFMark.Inside APFBuilder.FamiliesAsForms APFBuilder.Derived662 APFBuilder.Derived661

open scoped ComplexOrder

variable {n : ℕ} {eps : ℝ} {T : Outs n → DataRun n}

/-- how big a family's number is -/
noncomputable def size (P : Fam n) : ℝ := twoEnded (number P) (number P) 1

/-- what an event's branches ask, added up, before it is divided by the reference -/
noncomputable def allAsk (E : Ev n) : Matrix (Fin n) (Fin n) ℂ := (E.map fun S => (num S)ᴴ * num S).sum

/-- the first branch of the chapter's case: three nothings and two heading turns merged -/
def firstBranch (h : DataRun 2) : List (DataRun 2) := [nothing, nothing, nothing, h, h]

/-- the first branch, with `j` nothings kept apart from it -/
def withNothings (S : List (DataRun n)) (j : ℕ) : Ev n := S :: List.replicate j [nothing]

/-- nothing merged with the first ring knocked once -/
def lopsided : List (DataRun 2) := [nothing, DrawnOccupant.own 0 1]

end APFSib.Lines
