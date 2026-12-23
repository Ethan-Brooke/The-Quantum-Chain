/-
name: APFSEO_TheQuestionOfTheReferenceRingsOwnTwoOutputs
title: The question of the reference rings own two outputs
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What the rotating reference lets us ask" (Closet apf-seo/mobius-admission-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: absoluteTest. One wire and one reading.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheOriginalBlockForEachHoldAndEachDraw
import Definitions.Def_APFSEO_TheExchangeAsAOneHoldWord
import Theorems.Thm_APFSEO_One_original_word_for_each_word_of_the_rebuilt_pair_the_same_for_every_state_and_every_book_runs_exactly_when_it_runs
import Theorems.Thm_APFSEO_The_two_models_charge_differently_for_one_run_one_record_is_enough_if_only_the_relative_stage_is_asked_and_no_one_original_word_is_an_exchange_for_every_book

set_option autoImplicit false

namespace WireCheck

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open RingExperiment RawRotation

open APFMark.Inside LawsOfForm

/-- One wire and one reading ask whether the two outputs of the reference ring agree. -/
def absoluteTest : W := checkThen reconstruct (.nil G)

end WireCheck
