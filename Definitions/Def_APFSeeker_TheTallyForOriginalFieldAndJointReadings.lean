/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_TheTallyForOriginalFieldAndJointReadings
title: Tally in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, Tally141.lean and its original source and build records.
statement: The two integer components are the real and imaginary tallies of the original number.
-/
import Theorems.Thm_APFSeeker_the_ratio_statements_for_original_field_and_joint_readings
import Definitions.Def_APFOccupant_TheStripsSuperpositionFormReEntryOfTheTwoSidesTheCrossingOfOneTheRoundTheRoundTheOtherWayAndBothWaysHeldTogether
import Theorems.Thm_APFOccupant_the_ends_at_a_place_and_at_the_field_hold_for_contexts_of_any_number_of_held_rings_so_no_end_needs_two

set_option autoImplicit false

namespace Seeker.Tally141

open APFOccupant.AnyRings APFOccupant.StripForm Seeker.Ratio141

/-- The two integer components are the real and imaginary tallies of the original number. -/
def components (z : GaussianInt) : ℤ × ℤ := (z.re,z.im)

end Seeker.Tally141
