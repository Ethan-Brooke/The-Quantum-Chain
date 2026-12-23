/-
name: APFSEO_TheSecondRingsTurnAndTheCrossingAsHoldsOfThreeRings
title: The second rings turn and the crossing as holds of three rings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Where the two-ring half-flip runs" (Closet apf-seo/mobius-holds-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: turn, cross, obs, Runs. Read against a fixed ring.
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

def turn : Hold 2 := ⟨1,fun j => decide (j = 1),fun j => decide (j = 1)⟩

def cross : Hold 2 := ⟨Equiv.swap 0 1,fun _ => false,fun _ => true⟩

abbrev obs (m : Made) (x : StM m 2) : TwoRingStudy.Raw := readAgainst (m.outs 2 x.1)

/-- Only the operations inside the rebuilt world are asserted here.
    The word executes, preserves the empty book, and has no charged record. -/
def Runs (m : Made) (eps : NNReal) (l : List (Hold 2)) (x y : StM m 2) : Prop :=
  Executes (stepM m) (after l (Word.nil 2)) x y ∧ x.2 = ∅ ∧ y.2 = ∅ ∧
  obs m y = doneTo l (obs m x) ∧
  drawn (after l (Word.nil 2)) = ∅ ∧ resource 2 ⟨2,after l (Word.nil 2)⟩ = ∅ ∧
  calibration eps 2 (resource 2 ⟨2,after l (Word.nil 2)⟩) = 0

end RingExperiment
