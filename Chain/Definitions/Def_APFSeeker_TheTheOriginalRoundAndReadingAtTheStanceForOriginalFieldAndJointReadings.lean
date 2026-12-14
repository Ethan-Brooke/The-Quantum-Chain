/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_TheTheOriginalRoundAndReadingAtTheStanceForOriginalFieldAndJointReadings
title: The original round and reading at the stance in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Builder, pass 612; original supplier of Seeker 141, as identified in SOURCE_CORRESPONDENCE.json.
statement: 3. What the occupant, standing `r` rounds about its loop `s0`, reads at the square `s`.
-/
import Definitions.Def_APFOccupant_TheRoundAboutOneTurnedSquareTwiceRoundTheShearedTilingAndOnePeriodOfSideFourWithTheTubeSquaresAndTheShearedSquares
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false

namespace APFOccupant.NoRecordOfTheRound

open APFOne.TilingUnderH

/-- 1. One step of the occupant's hold: one round on its stance. -/
def roundStep (r : ZMod 4) : ZMod 4 := r + 1

/-- 2. The square `s` taken `n` rounds about the square `s0`. -/
def roundsAbout (s0 : ℤ × ℤ) (n : ℕ) (s : ℤ × ℤ) : ℤ × ℤ := (rotSq s0)^[n] s

open Classical in

/-- 3. What the occupant, standing `r` rounds about its loop `s0`, reads at the square `s`. -/
noncomputable def readAt (W : Set (ℤ × ℤ)) (s0 s : ℤ × ℤ) (r : ZMod 4) : Bool :=
  decide (roundsAbout s0 r.val s ∈ W)

end APFOccupant.NoRecordOfTheRound
