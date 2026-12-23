/-
name: APFSEO_TwoDataRingsPutBackIntoTheMemoryOfTwoModulators
title: Two data rings put back into the memory of two modulators
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Where the two-ring half-flip runs" (Closet apf-seo/mobius-holds-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: pack, dataPair, path. The two one-cell memories side by side.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheReadingMadeOfWholeWordsFromTheSeat
import Theorems.Thm_APFSEO_One_word_from_the_seat_covers_the_preparation_the_steps_between_the_test_and_every_draw_at_one_bill_of_four_units_and_four_such_bills_read_the_two_channels_at_each_stage

set_option autoImplicit false

namespace RingExperiment

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open MobiusStudy TwoRingStudy Complex

open APFMark.Inside APFMark.Wired

/-- Put the two one-cell memories and their two blocks of nine marks back
    in the original two-modulator context, without a new control bit. -/
def pack (x : ofMarks.X 1) : APFMark.Inside.St twoModulators :=
  ((fun r => (x r).1.1 0,fun j =>
    if h : j.val < 9 then (x 0).1.2 ⟨j.val,h⟩
    else (x 1).1.2 ⟨j.val - 9,by
      have hj : j.val < 18 := j.isLt
      change j.val - 9 < 9
      omega⟩) : APFMark.Listed.St (1,17))

def dataPair (x : ofMarks.X 2) : ofMarks.X 1 := fun i => x i.succ

noncomputable def path (l : List (Hold 2)) (x : ofMarks.X 2) : ofMarks.X 2 :=
  l.foldl (fun y h => ofMarks.act 2 (lift h) y) x

end RingExperiment
