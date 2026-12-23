/-
name: APFSEO_TheCrossingAsFiveOrdinaryHolds
title: The crossing as five ordinary holds
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Where the two-ring half-flip runs" (Closet apf-seo/mobius-holds-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: crossingWord. An exchange and four single knocks.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TwoDataRingsPutBackIntoTheMemoryOfTwoModulators
import Theorems.Thm_APFSEO_The_moves_of_that_trial_are_run_on_two_data_rings_by_wires_of_the_original_two_modulators_one_list_for_each_word_the_same_for_every_memory

set_option autoImplicit false

namespace RingExperiment

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open MobiusStudy TwoRingStudy Complex

/-- The crossing can also be reached with ordinary ring operations, starting
    at the empty word. The exchange acts first, then two turns on each ring. -/
def crossingWord : List (Hold 2) :=
  [exchangeHold,oneKnock 0,oneKnock 0,oneKnock 1,oneKnock 1]

end RingExperiment
