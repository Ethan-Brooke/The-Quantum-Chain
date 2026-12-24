/-
name: APFSEO_TheGreatestDrawOfATrialAndTheReadingMadeOfFourBills
title: The greatest draw of a trial and the reading made of four bills
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Where the two-ring half-flip runs" (Closet apf-seo/mobius-holds-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: greatest, billReading, meter. Computed from the outputs after the test hold.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheScoreReadFromABillAndTheFourReferences
import Definitions.Def_APFSEO_TheSecondRingsTurnAndTheCrossingAsHoldsOfThreeRings
import Theorems.Thm_APFSEO_On_held_rings_the_greatest_draw_after_a_fixed_hold_is_one_set_its_bill_less_half_the_full_bill_is_the_score_and_four_such_bills_are_the_two_channels
import Theorems.Thm_APFSEO_On_held_rings_every_four_bit_reading_is_prepared_by_a_hold_from_one_seat_with_no_record_and_four_turns_or_two_crossings_bring_back_all_that_can_follow

set_option autoImplicit false

namespace RingExperiment

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open MobiusStudy TwoRingStudy Complex

/-- The greatest admissible draw is computed from the post-test bits. -/
def greatest (e p : TwoRingStudy.Raw) : Finset (Rd 2) :=
  marked (doneTo [toSeat e] p)

noncomputable def billReading (eps : NNReal) (e p : TwoRingStudy.Raw) : ℝ :=
  (calibration eps 2 (resource 2 ⟨2,testWord [toSeat e] (greatest e p)⟩) : ℝ) -
    (calibration eps 2 (resource 2 (whole 2).val) : ℝ) / 2

noncomputable def meter (m : Made) (eps : NNReal) (x : StM m 2) : Ket :=
  fromScores (billReading eps) (obs m x)

end RingExperiment
