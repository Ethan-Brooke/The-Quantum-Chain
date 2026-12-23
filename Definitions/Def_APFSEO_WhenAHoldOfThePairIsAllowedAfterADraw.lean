/-
name: APFSEO_WhenAHoldOfThePairIsAllowedAfterADraw
title: When a hold of the pair is allowed after a draw
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What the rotating reference lets us ask" (Closet apf-seo/mobius-admission-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: allowed, blocked. And when an exchange is shut out by it.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_EveryStepFollowedByACommonQuarterTurnOfThePair
import Theorems.Thm_APFSEO_The_two_runs_are_told_apart_as_well_when_the_whole_pair_takes_a_common_quarter_turn_after_every_step

set_option autoImplicit false

namespace WireCheck

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open RingExperiment RawRotation

def allowed (m : Made) (h : Hold 2) (x : StM m 1) :=
  ∃ y, stepM m 1 1 (Fr.hold h) x y

def blocked (m : Made) (l : List (Hold 2)) (b : Bool) :=
  (∃ y, Executes (stepM m) (offer l b) (seatM m 1) y) ∧
  ∀ y, Executes (stepM m) (offer l b) (seatM m 1) y →
    y.2 = {(0,b)} ∧ allowed m (commonHold 2) y ∧ ¬ allowed m exchangeHold y

end WireCheck
