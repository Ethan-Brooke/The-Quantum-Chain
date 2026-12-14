/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_TheSignProbeForOrientedSquareReadings
title: Sign probe in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, SignProbe143.lean and its original source and build records.
statement: Defines sign probe data for oriented square readings, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_square_statements_for_oriented_square_readings
import Theorems.Thm_APFSeeker_the_planar_trial_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.SignProbe143

open APFOne APFOne.Quarter APFPaper6.TwoWaysGrid APFPaper6.TwoWays

open APFPaper6.TurnRule3 APFPaper6.MarkGrid

open APFOne.TicksBeforePair (site)

open Seeker.Native142 (slice next sliceTick)

open Seeker.Trial142 (reached served carried clock physicalField)

open Seeker.TrialField140 (liftRoom)

open Seeker.PlanarTrial142 (pick inlet)

def detector : V3 := ⟨0,1,5⟩

def seed (p : V3) : Joint2 :=
  if p = Pickup142.point then (Pickup142.zeroN,Pickup142.startRow) else zeroJ

def value (L : LinksQ) : Nat → V3 → Joint2
  | 0 => seed
  | n+1 => next L (clock n+1) (value L n)

end Seeker.SignProbe143
