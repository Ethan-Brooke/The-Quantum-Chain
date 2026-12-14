/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_TheTubeForOrientedSquareReadings
title: Tube in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, Tube143.lean and its original source and build records.
statement: The signed horizontal square counts in the existing checkerboard link table.
-/
import Theorems.Thm_APFSeeker_the_global_statements_for_oriented_square_readings
import Theorems.Thm_APFSeeker_the_reference_statements_for_oriented_square_readings
import Definitions.Def_APFOne_TheHandOfThreeTablesAPlaceReadsAPlaceMovedLinksTurnedOverAndReadFromMovedPlacesAFieldsMirrorTheCheckerboardHandsAndTheTubeForm

set_option autoImplicit false

namespace Seeker.Tube143

open APFOne.Quarter APFOne.TilingUnderH APFOne.TubesInSpace APFOne.TheHandOfAPlace

open APFPaper6.TurnRule3 Seeker.Incidence139

def row (rev : Bool) (x y : ℤ) : ZMod 4 :=
  let a := cbLinks 1 ⟨x,y,0⟩
  if rev then -a else a

/-- The signed horizontal square counts in the existing checkerboard link table. -/
def pattern (rev : Bool) (x y : ℤ) : ZMod 4 := row rev (x+1) y - row rev x y

end Seeker.Tube143
