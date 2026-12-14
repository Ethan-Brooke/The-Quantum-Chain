/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 148
name: APFSeeker_TheStripControlForPerpendicularStripReading
title: Strip control in the perpendicular strip reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 148, StripControl148.lean and its original source and build records.
statement: Leave the queried strip in place and shift the adjacent strip starting at column 4.
-/
import Theorems.Thm_APFSeeker_the_strip_read_statements_for_horizontal_strip_reading

set_option autoImplicit false

namespace Seeker.StripControl148

open Seeker.StripRead147 Seeker.Rect616 Seeker.Patterns139

open APFOne.TilingUnderH APFOne.TubesInSpace Seeker.Incidence139

/-- Leave the queried strip in place and shift the adjacent strip starting at column 4. -/
def remoteShift (x : ℤ) : ℤ := if x = 4 then 1 else 0

end Seeker.StripControl148
