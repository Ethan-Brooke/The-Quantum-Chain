/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 139
name: APFSeeker_OrderedCoefficientsOfTwoClockMoments
title: In the fixed order of the two actual clock moments the reverse round gives the opposed drawing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 139 at 87a9ab9d8ee7f31488adacdef21f203220aca9e7; original declarations in StripMoment139; Builder pass 608, section 3.
statement: In the fixed order of the two actual clock moments the reverse round gives the opposed drawing.
-/
import Definitions.Def_APFSeeker_TheSelectiveSignOnTheSecondClockMoment
import Definitions.Def_APFOccupant_TheStripsSuperpositionFormReEntryOfTheTwoSidesTheCrossingOfOneTheRoundTheRoundTheOtherWayAndBothWaysHeldTogether

set_option autoImplicit false

namespace Seeker.StripMoment139

open APFOriented APFPaper5.K2.RunOfKnocks APFPaper5.K2.Record145
open APFOccupant.StripForm Seeker.Anchor139

/-- The unturned moment first and its rest moment second; the order fixes the signs. -/
def coefficients (x : Bool × Bool) (c : Drawing (Bool × Bool)) : ℤ × ℤ :=
  (c x, c (knock (knock x)))

def drawPair (x : Bool × Bool) (p : ℤ × ℤ) : Drawing (Bool × Bool) :=
  fun y => p.1 * once x y + p.2 * once (knock (knock x)) y

end Seeker.StripMoment139
