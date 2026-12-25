/-
name: APFBuilder_WhatEachRunOfTheSixteenHas
title: What each run of the sixteen has
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, session EthanBrooke-01WrrBvu, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: Shape. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_WhatItIsToLeaveARecordAsItWasAndForALineOfThePageToLetARunByAndToDoAsMuchWhateverIsRecorded
import Definitions.Def_APFSib_TwoRingsWithTwoStepsAndNothingElse
import Theorems.Thm_APFBuilder_A_context_does_as_much_as_the_page_whatever_is_recorded_exactly_when_each_of_its_rings_can_be_turned_by_itself_and_it_is_one_piece_from_two_rings_up
import Theorems.Thm_APFSib_Two_rings_with_two_steps_and_only_sixteen_actions_are_one_piece_with_the_common_knock_and_tests_of_their_own_so_the_class_holds_more_than_the_drawn_example

set_option autoImplicit false

namespace APFBuilder.OnceARecordIsKept

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike through

open APFSib.K5OnTheOccupant

open APFSib.ClosingOnTheOccupant (outerOf rho outerOf_ends Kept)

open APFSib.EveryContext APFSib.AnyContext APFSib.StandsFor

open APFSib.DrawnOccupant (DataRun Settled' data testsOf they_test MarksAll settled_by_the_readings phases_data ph_on outOf_crossed crossed)

open APFSib.TheMoverDrawn (Name on Out runs doesTo twoMovers outOf)

open APFBuilder.TheBookDrawn (held Touches)

open scoped ComplexOrder

/-- the shape of all that the two steps can do -/
def Shape (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (M 0 1 = 0 ∧ M 1 0 = 0 ∧ (M 0 0 = M 1 1 ∨ M 0 0 = -M 1 1)) ∨ (M 0 0 = 0 ∧ M 1 1 = 0 ∧ (M 0 1 = Complex.I * M 1 0 ∨ M 0 1 = -(Complex.I * M 1 0)))

end APFBuilder.OnceARecordIsKept
