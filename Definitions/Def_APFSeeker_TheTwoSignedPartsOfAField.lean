/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 139
name: APFSeeker_TheTwoSignedPartsOfAField
title: The same local forward and backward strip rounds and their sum act on each nonzero face in both incidence examples
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 139 at 87a9ab9d8ee7f31488adacdef21f203220aca9e7; original declarations in StripLaw139; Builder pass 608, section 3.
statement: The same local forward and backward strip rounds and their sum act on each nonzero face in both incidence examples.
-/
import Definitions.Def_APFSeeker_OrientedSquareFluxAndTwoLinkFields
import Definitions.Def_APFOccupant_TheStripsSuperpositionFormReEntryOfTheTwoSidesTheCrossingOfOneTheRoundTheRoundTheOtherWayAndBothWaysHeldTogether
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace

set_option autoImplicit false

namespace Seeker.StripLaw139

open Seeker.Incidence139 APFOne.TubesInSpace APFOne.SibsFluxClosure
open APFOccupant.StripForm APFPaper6.TurnRule3 APFSib.Links

def part (against : Bool) (q : Num4) : ℤ × ℤ :=
  if against then (q.y, q.z) else (q.r, q.x)

end Seeker.StripLaw139
