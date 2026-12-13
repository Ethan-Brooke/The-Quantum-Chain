/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_TheRatioForOriginalFieldAndJointReadings
title: Ratio in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, Ratio141.lean and its original source and build records.
statement: Both rings have the same list of ways. The second tally adds one more heading at each ring.
-/
import Theorems.Thm_APFOccupant_calling_said_of_the_whole_reads_the_whole_drawn_over_as_the_whole_so_what_is_read_through_the_number_is_blind_to_a_common_scale_and_the_held_ways_are_not

set_option autoImplicit false

namespace Seeker.Ratio141

open APFOccupant.AnyRings APFOccupant.ScaleReading

/-- One test on the first ring's number. Its four axes are permuted by a common knock. -/
def axis (a : GaussianInt) : Prop := a.re = 0 ∨ a.im = 0

def reading (t : WayN 2 → ℤ) : Prop := axis (numN t 0)

/-- Both rings have the same list of ways. The second tally adds one more heading at each ring. -/
def diagonal (extra : Bool) (v : WayN 2) : ℤ :=
  if v.2.1 then 0 else if v.2.2 && !extra then 0 else 1

end Seeker.Ratio141
