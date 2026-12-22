/-
name: APFSib_HowManyFirstOutputsAreUnmarkedHowManyAreMarkedAndTheSignedCountAsTheRingIsTurned
title: How many first outputs are unmarked, how many are marked, and the signed count as the ring is turned
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, literature review 3, Closet 16d429704, 22 December 2026, on the author's word to him of 11:40, "Let's do a lot review here to ground ourselves properly";
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. unmarked, marked: how many members of a family leave the first output of ring r unmarked, and how many marked.
 2. turning: what the signed count becomes as the ring is turned by an angle.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper10_FirstJetGeometryOfPaper10WithItsAffineCurveMadePublic
import Definitions.Def_APFSib_TheSignedCountOfOneRingWhatItsFirstOutputShowsTheTurnOfOneRingAndOneRingTurnedAgainstTheOthers
import Theorems.Thm_APFSib_one_rings_signed_count_and_its_rate_of_change_settle_its_number_loops_turn_it_through_the_circle_to_any_fineness_and_a_later_test_sees_every_such_turn

set_option autoImplicit false

namespace APFSib.K3OnTheOccupant

open APFPaper10.FirstJetGeometry APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie

open APFPaper1.RecordOccupant APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords

open APFSib.K1OnNRings APFSib.K2Readout APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence

open APFSib.K1Finish APFSib.HeldRingWorld APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments

open APFSib.K1FromTheTable APFSib.K2OnTallies Matrix APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ}

/-- How many members of a family leave ring `r`'s first output unmarked. -/
def unmarked (r : Fin n) (P : List (Outs n)) : ℕ := P.countP fun p => !p (r, false)

/-- How many leave it marked. -/
def marked (r : Fin n) (P : List (Outs n)) : ℕ := P.countP fun p => p (r, false)

/-- What a family's signed count becomes as its ring is turned by the angle `t`. -/
noncomputable def turning (r : Fin n) (P : List (Outs n)) : ℝ → ℝ :=
  fun t => shown (Complex.exp (t * Complex.I) * famNum P r)

end APFSib.K3OnTheOccupant
