/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_TheSignPairForOrientedSquareReadings
title: Sign pair in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, SignPair143.lean and its original source and build records.
statement: Defines sign pair data for oriented square readings, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_sign_probe_statements_for_oriented_square_readings

set_option autoImplicit false

namespace Seeker.SignPair143

open APFOne APFOne.Quarter APFPaper6.TwoWaysGrid APFPaper6.TwoWays

open APFPaper6.TurnRule3

open APFOne.TicksBeforePair (site)

open Seeker.Native142 (slice)

open Seeker.SignProbe143 (value flightField)

open Seeker.Trial142 (reached served)

open Seeker.TrialField140 (liftRoom)

open Seeker.PlanarTrial142 (pick inlet)

def detector : V3 := ⟨1,4,0⟩

end Seeker.SignPair143
