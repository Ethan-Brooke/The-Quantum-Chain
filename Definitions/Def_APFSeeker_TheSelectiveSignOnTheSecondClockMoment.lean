/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 139
name: APFSeeker_TheSelectiveSignOnTheSecondClockMoment
title: Raw carries preserve nonnegative counts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 139 at 87a9ab9d8ee7f31488adacdef21f203220aca9e7; original declarations in Anchor139; Builder pass 608, section 3.
statement: Raw carries preserve nonnegative counts. A signed operation changes the second coefficient of the clock drawing.
-/
import Definitions.Def_APFPaper5_K2_UnderRecord145AHoldIsTheKnocksMomentsSuperposedOnAPlacesTwoOutputsTheClocksTwoMomentsTheirCarryAndNumber

set_option autoImplicit false

namespace Seeker.Anchor139

open APFOriented APFPaper5.K2.RunOfKnocks APFPaper5.K2.Record145

/-- Change the orientation of the coefficient at the second moment only. -/
def signSecond (x : Bool × Bool) (c : Drawing (Bool × Bool)) : Drawing (Bool × Bool) :=
  fun y => if y = knock (knock x) then -(c y) else c y

end Seeker.Anchor139
