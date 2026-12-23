/-
name: APFSEO_TheScoreReadFromABillAndTheFourReferences
title: The score read from a bill and the four references
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Where the two-ring half-flip runs" (Closet apf-seo/mobius-holds-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: view, centered, channels, four. Said of the reading against the fixed ring.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TwoHeldRingsReadByHalfTheirSumAndHalfTheirDifference
import Theorems.Thm_APFSEO_On_two_rings_read_by_sum_and_difference_the_second_rings_quarter_turn_is_a_half_step_of_the_exchange_though_no_hold_taken_twice_exchanges_the_two_phases_themselves

set_option autoImplicit false

namespace RingExperiment

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open MobiusStudy TwoRingStudy Complex

/-- The actual reading, relative to the extra reference ring. -/
abbrev view (m : Made) (x : StM m 2) : TwoRingStudy.Raw := readAgainst (m.outs 2 x.1)

noncomputable def centered (eps : NNReal) (e p : TwoRingStudy.Raw) : ℝ :=
  (eps : ℝ) * APFSib.K1OnNRings.score (phases e) (phases p)

noncomputable def channels (eps : NNReal) (o : TwoRingStudy.Raw) : Ket :=
  fromScores (centered eps) o

def four : Fin 4 → TwoRingStudy.Raw := ![same,TwoRingStudy.opposite,cknock same,cknock TwoRingStudy.opposite]

end RingExperiment
