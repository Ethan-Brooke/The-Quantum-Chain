/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 147
name: APFSeeker_TheStripReadForHorizontalStripReading
title: Strip read in the horizontal strip reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 147, StripRead147.lean and its original source and build records.
statement: Each pair of columns can choose its own vertical offset.
-/
import Theorems.Thm_APFSeeker_the_planar_trial_statements_for_link_geometry_and_receiver_execution
import Theorems.Thm_APFSeeker_the_models_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.StripRead147

open APFOne APFOne.Quarter APFOne.TilingUnderH APFOne.TubesInSpace

open Seeker.Incidence139 Seeker.Rect616

open APFPaper1.Continuation Seeker.PlanarTrial142

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.TrialField140 (liftRoom)

open Seeker.Trial142 (served)

open Seeker.Pair083 (named83)

/-- Each pair of columns can choose its own vertical offset. -/
def pattern (d : ℤ → ℤ) (x y : ℤ) : ZMod 4 :=
  if x % 2 = 0 ∧ (y - d x) % 2 = 0 then 1 else 0

def oneShift (x : ℤ) : ℤ := if x = 2 then 1 else 0

end Seeker.StripRead147
