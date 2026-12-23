/-
name: APFSEO_EveryStepFollowedByACommonQuarterTurnOfThePair
title: Every step followed by a common quarter turn of the pair
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "A reference carried by the raw form" (Closet apf-seo/mobius-raw-rotation-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: rotating, pairRun. The frame moves through the whole run.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_OneDrawOfANamedRelativeMarkAndTheStagesOfTwoRuns
import Theorems.Thm_APFSEO_On_two_raw_rings_with_no_third_for_reference_one_draw_at_one_unit_tells_the_run_with_the_crossing_from_the_run_without_and_a_common_turn_never_shows_in_what_is_allowed

set_option autoImplicit false

namespace RawRotation

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open RingExperiment MobiusStudy TwoRingStudy Complex

/-- Follow every data intervention with the same quarter-turn of the raw pair. -/
def rotating : List (Hold 2) → List (Hold 2)
  | [] => []
  | h :: l => h :: commonHold 2 :: rotating l

open APFMark.Inside APFMark.Wired

noncomputable def pairRun (l : List (Hold 2)) (x : ofMarks.X 1) : ofMarks.X 1 :=
  l.foldl (fun z h => ofMarks.act 1 h z) x

end RawRotation
