/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_TheStanceForOriginalFieldAndJointReadings
title: Stance in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, Stance141.lean and its original source and build records.
statement: Reading a named square at its fixed address leaves its label in place as the stance advances.
-/
import Definitions.Def_APFSeeker_TheTheOriginalRoundAndReadingAtTheStanceForOriginalFieldAndJointReadings
import Definitions.Def_APFSib_AnOccupantsRecordsWhatAProcessKeepsB06sLastSentenceAndTheBasementsReEntryOfTheMarkRoundItsOwnCellTyped
import Theorems.Thm_APFOccupant_the_round_about_one_turned_square_with_one_at_every_place_gives_the_tube_array_twice_round_does_not_and_least_price_cannot_tell_the_tube_array_from_the_sheared_tiling

set_option autoImplicit false

namespace Seeker.Stance141

open APFOccupant.OneRound APFOccupant.NoRecordOfTheRound APFOne.TilingUnderH

open APFSib.RecordBlindRoute

open Classical

/-- Reading a named square at its fixed address leaves its label in place as the stance advances. -/
noncomputable def addressed (W : Set (ℤ × ℤ)) (s : ℤ × ℤ) (_ : ZMod 4) : Bool :=
  decide (s ∈ W)

end Seeker.Stance141
