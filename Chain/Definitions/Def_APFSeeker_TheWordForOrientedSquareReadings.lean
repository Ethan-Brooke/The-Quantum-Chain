/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_TheWordForOrientedSquareReadings
title: Word in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, Word143.lean and its original source and build records.
statement: Defines word data for oriented square readings, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_word_bill_statements_for_oriented_square_readings

set_option autoImplicit false

namespace Seeker.Word143

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter

open APFOne.OccupiedFlight (charge)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Trial142 (context tick reached flightRun served uniqueEnd)

open Seeker.PlanarTrial142 (pick inlet pickKey pickAddr)

open Seeker.TrialField140 (liftRoom)

open Seeker.Pair083 (named83)

open Seeker.Dispatch (keys)

open Seeker.Return (satisfies)

def test (s : StQ gTwo) (side : Bool) := TwoWaysGrid.openFirstAt point side (cut s).1.1.2

end Seeker.Word143
